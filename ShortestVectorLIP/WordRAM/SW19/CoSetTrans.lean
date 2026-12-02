import ShortestVectorLIP.WordRAM.SW19.CoSetObj2
import ShortestVectorLIP.WordRAM.SW19.CoSetLayout
import ShortestVectorLIP.WordRAM.SW19.CoApiBranch2

/-!
# [SW19, Lemma 15] on the word RAM: the resumption of the transitive case of CL_Set (M9, W5)

`CoSet.TransResumeW C` refines `setCoResume O` on the states `trans N x D ys i acc` (kind `3`) of
the coroutine `setCo O` (`WordRAM/SW19/CoSet.lean`), for the oracle `O` of the membership code `C`.
Its frame has the cell layout of the branch loop (`BranchFrameAt`), so the phases of
`BranchResumeW C setObjW` (`WordRAM/SW19/CoApiBranch2.lean`) are reused: `phaseA1` (the cells of
the frame), `phaseA2` (`Λ = a.get N`, the relabeled object `(emb x, Δρ)^{Λ.1}` by `setObjW`, its key
`brKey O r Λ` by `SerW`), `phaseB` (the update of the answers of least key) and `phaseFinal` (the
merge of the answers of least key, the done record). Only the next request differs (`transNext`:
the class instance `ys[i + 1]` with the allowed coset `Δρ` of `r`). It proves no numbered statement
of [SW19] or of the paper.

## Main results

* `transNext_exec`: the request `[4, N, →ys[i+1], →Δρ]`, the frame of
  `trans N x D ys (i + 1) acc'` and the call record;
* `exec`: **one resumption of the transitive case is `setCoResume O (.trans N x D ys i acc) a`**,
  within `time C (.trans …) a` instructions and `alloc C (.trans …) a` cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

namespace TransResumeW

open BranchResumeW

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The next class**: its request `[4, N, →ys[i+1], →Δρ]`, the frame, the call record. -/
def transNext : Code .standard (40 + bkB C setObjW) := ram[
  t ← pbs + one; t ← t + i1; c1 ← *t;
  rq ← frontier; u ← *q; *rq ← u;
  t ← rq + one; s ← q + one; u ← *s; *t ← u;
  t ← t + one; *t ← c1;
  t ← t + one; s ← s + one; s ← s + one; u ← *s; *t ← u;
  fr ← t + one; ctg ← #4; *fr ← ctg;
  t ← fr + one; ckd ← #3; *t ← ckd;
  t ← t + one; *t ← q;
  t ← t + one; *t ← pbs;
  t ← t + one; *t ← i1;
  t ← t + one; *t ← nmu;
  t ← t + one; *t ← nch;
  t ← t + one; *t ← ncnt;
  res ← t + one; *res ← zero;
  t ← res + one; *t ← rq;
  t ← t + one; *t ← fr;
  t ← t + one; frontier ← t ]

/-- **One resumption of the transitive case.** -/
def program : Code .standard (40 + bkB C setObjW) := ram[
  ⟪phaseA C setObjW⟫; ⟪phaseB C setObjW⟫; len ← *pbs; i1 ← ii + one;
  if i1 < len then [ ⟪transNext C⟫ ] else [ ⟪phaseFinal C setObjW⟫ ] ]

/-- The instruction bound of phase A for the request `r`. -/
def timeA (r : Req) : ℕ :=
  AnsGetW.time r.deg + setObjW.time r + SerW.time C r.deg (Keys.objSize (reqObj r)) + 60

/-- The cells of phase A for the request `r`. -/
def allocA (r : Req) : ℕ :=
  AnsGetW.alloc r.deg + setObjW.alloc r + SerW.alloc C r.deg (Keys.objSize (reqObj r))

/-- **The instruction bound of one resumption.** -/
def time : SetCoSt → Ans → ℕ
  | .trans N x D _ _ acc, a =>
    timeA C (.set N x D) + tB (brKey O (.set N x D) (a.get N)).length +
      timeFinalOf C (minSel (brKey O (.set N x D)) (a.get N :: acc)).reverse + 80
  | _, _ => 0

/-- **The cells used by one resumption.** -/
def alloc : SetCoSt → Ans → ℕ
  | .trans N x D _ _ acc, a =>
    allocA C (.set N x D) + allocFinalOf C (minSel (brKey O (.set N x D)) (a.get N :: acc)).reverse +
      20
  | _, _ => 0

set_option maxHeartbeats 4000000 in
/-- **The next class on the word RAM.** -/
theorem transNext_exec {w : ℕ} (z : Data (40 + bkB C setObjW)) {F Qa Ysa N : ℕ}
    {x : SetInst N} {D : LCoset N} {ys : List (SetInst N)} {i : ℕ} {acc' : List (LCoset N)}
    (hF : z.regs frontier = F) (hzero : z.regs zero = 0) (hone : z.regs one = 1)
    (hq : z.regs q = Qa) (hreq : CoReqAt w z.mem Qa (.set N x D) F)
    (hpbs : z.regs pbs = Ysa) (hys : SetInstListAt w z.mem Ysa ys F)
    (hi1 : z.regs i1 = i + 1) (hlt : i + 1 < ys.length) (hlen : acc'.length = i + 1)
    (hmu : ∃ μ', WordListAt w z.mem (z.regs nmu) μ' F ∧
      (∀ b ∈ acc', μ' ≤ brKey O (.set N x D) b) ∧ ∃ b ∈ acc', brKey O (.set N x D) b = μ')
    (hch : MatchChainAt w z.mem (z.regs nch) (minSel (brKey O (.set N x D)) acc') F)
    (hcnt : z.regs ncnt = (minSel (brKey O (.set N x D)) acc').length)
    (hfit : Fits w (F + 15)) :
    ∃ y, ExecWithin w (transNext C) z y tNext ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res)
        (.call (.set N ys[i + 1] D) (.trans N x D ys (i + 1) acc')) (y.regs frontier) ∧
      y.regs frontier = F + 15 ∧ (∀ c < F, y.mem c = z.mem c) ∧
      ∀ j : Fin (40 + bkB C setObjW), j.val < 6 → j ≠ frontier → j ≠ res →
        y.regs j = z.regs j := by
  obtain ⟨Nm, hNm⟩ : ∃ v, z.regs nmu = v := ⟨_, rfl⟩
  obtain ⟨Nc, hNc⟩ : ∃ v, z.regs nch = v := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ : ∃ v, z.regs ncnt = v := ⟨_, rfl⟩
  rw [hNm] at hmu
  rw [hNc] at hch
  rw [hCn] at hcnt
  have hQf := hreq.lt
  have hYf := hys.1
  have hQ0 : z.mem Qa = 4 := hreq.tag
  have hQ1 : z.mem (Qa + 1) = N := hreq.size
  have hD : LCosetAt w z.mem (z.mem (Qa + 3)) D F := hreq.coset
  obtain ⟨D1, hD1⟩ : ∃ v, z.mem (Qa + 1 + 1 + 1) = v := ⟨_, rfl⟩
  rw [show Qa + 3 = Qa + 1 + 1 + 1 by omega, hD1] at hD
  have hc1 : SetInstAt w z.mem (z.mem (Ysa + 1 + (i + 1))) ys[i + 1] F := hys.2.2 (i + 1) hlt
  obtain ⟨C1, hC1⟩ : ∃ v, z.mem (Ysa + 1 + (i + 1)) = v := ⟨_, rfl⟩
  rw [hC1] at hc1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have fB : Fits w (Ysa + 1 + (i + 1)) := hfit.of_le (by omega)
  have fQ : Fits w (Qa + 1 + 1 + 1) := hfit.of_le (by omega)
  have hqy : ∀ m' : ℕ → ℕ, (∀ c < F, m' c = z.mem c) → CoReqAt w m' Qa (.set N x D) (F + 15) :=
    fun m' hm => (hreq.mono_mem hm).mono (by omega)
  unfold transNext
  wram_exec [hpbs, hi1, hC1, hq, hF, hzero, hone, hNm, hNc, hCn, hQ0, hQ1, hD1]
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp, fun j hj h₁ h₂ => ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show CoReqAt w _ _ (.set N ys[i + 1] D) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show SetInstAt w _ _ ys[i + 1] _
        wram_simp
        exact (hc1.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ D _
        wram_simp
        exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · show SetStateAt O w _ _ (.trans N x D ys (i + 1) acc') _
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, ?_, by wram_simp, hlt, hlen,
        fun _ => ?_, ?_, by wram_simp; rw [hcnt]⟩
      · wram_simp
        exact hqy _ fun c hc => by sw19co_upd
      · wram_simp
        exact (hys.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · obtain ⟨μ', hμw, hle, hex⟩ := hmu
        refine ⟨μ', ?_, hle, hex⟩
        wram_simp
        exact (hμw.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · wram_simp
        exact (hch.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · rcases j with ⟨j, hj'⟩
    simp only at hj
    interval_cases j <;> first | (wram_simp; done) | (exfalso; exact h₁ rfl) | (exfalso; exact h₂ rfl)

/-- The resumption of the transitive case, unfolded. -/
theorem setCoResume_trans_eq {N : ℕ} (xs : SetInst N) (D : LCoset N) (ys : List (SetInst N))
    (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    setCoResume O (.trans N xs D ys i acc) a =
      if h : i + 1 < ys.length then .call (.set N ys[i + 1] D) (.trans N xs D ys (i + 1) (a.get N :: acc))
      else .done ⟨N, merge O (minSel (brKey O (.set N xs D)) (a.get N :: acc)).reverse⟩ := by
  rw [setCoResume_trans, collectStep]
  by_cases h : i + 1 < ys.length
  · rw [dite_eq_left (by rw [List.length_map]; exact h), dite_eq_left h, List.getElem_map]
  · rw [dite_eq_right (by rw [List.length_map]; exact h), dite_eq_right h, setTransFin,
      minSel_reverse]
    rfl

set_option maxHeartbeats 8000000 in
/-- **One resumption of the transitive case on the word RAM** (refines `setCoResume O` on the
states of kind `3`, `O` the oracle of `C`). With a state `trans N x D ys i acc` at `pf`
(`SetStateAt`) and an answer `a` at `pa` (`CoAnsAt`), below the frontier `f`, `radix w` in `beta`,
`w / 2` in `half`, and `f + alloc C s a` fitting a word, the program writes the outcome record of
`setCoResume O s a` at the address in `res`, within `time C s a` instructions; the frontier ends in
`[f, f + alloc C s a]`, memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkB C setObjW)) {f N : ℕ} {xs : SetInst N}
    {D : LCoset N} {ys : List (SetInst N)} {i : ℕ} {acc : List (LCoset N)} {a : Ans}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hst : SetStateAt O w x.mem (x.regs pf) (.trans N xs D ys i acc) f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + alloc C (.trans N xs D ys i acc) a)) :
    ∃ y, ExecWithin w (program C) x y (time C (.trans N xs D ys i acc) a) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res)
        (setCoResume O (.trans N xs D ys i acc) a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C (.trans N xs D ys i acc) a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pf = x.regs pf ∧ y.regs pa = x.regs pa ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨p, hp⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hp] at hst ⊢
  rw [hPa]
  rw [hPa] at ha
  obtain ⟨hpf, -, -, hreq, hys, hi, hilt, hlen, hmu, hch, hcnt⟩ := hst
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (p + 2) = v := ⟨_, rfl⟩
  rw [hQ] at hreq
  have hQf := hreq.lt
  have hYf := hys.1
  have hlenY := hys.2.1
  have hdeg : (Req.set N xs D).deg = N := rfl
  have hal : alloc C (.trans N xs D ys i acc) a = allocA C (.set N xs D) +
      allocFinalOf C (minSel (brKey O (.set N xs D)) (a.get N :: acc)).reverse + 20 := rfl
  have htm : time C (.trans N xs D ys i acc) a = timeA C (.set N xs D) +
      tB (brKey O (.set N xs D) (a.get N)).length +
      timeFinalOf C (minSel (brKey O (.set N xs D)) (a.get N :: acc)).reverse + 80 := rfl
  have hal' : allocA C (.set N xs D) = AnsGetW.alloc (Req.set N xs D).deg +
      setObjW.alloc (.set N xs D) +
      SerW.alloc C (Req.set N xs D).deg (Keys.objSize (reqObj (.set N xs D))) := rfl
  have htm' : timeA C (.set N xs D) = AnsGetW.time (Req.set N xs D).deg +
      setObjW.time (.set N xs D) +
      SerW.time C (Req.set N xs D).deg (Keys.objSize (reqObj (.set N xs D))) + 60 := rfl
  have hGA : AnsGetW.alloc (Req.set N xs D).deg = N + 5 := rfl
  -- Phase A1
  obtain ⟨y₁, hy₁, y₁zero, y₁one, y₁two, y₁q, y₁pbs, y₁ii, y₁pmu, y₁pch, y₁cnt, y₁dg, y₁mem,
      y₁low⟩ :=
    phaseA1_exec C setObjW x (r := .set N xs D) hp hQ hreq.tag hreq.size
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by rw [hdeg]; omega))
      (hfit.of_le (by omega))
  have y₁f : y₁.regs frontier = f := by rw [y₁low frontier (by simp), hf]
  have y₁beta : y₁.regs beta = radix w := by rw [y₁low beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [y₁low half (by simp), hhalf]
  have y₁pa : y₁.regs pa = Pa := by rw [y₁low pa (by simp), hPa]
  have y₁pf : y₁.regs pf = p := by rw [y₁low pf (by simp), hp]
  -- Phase A2
  obtain ⟨y₂, hy₂, hΛ, hK, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
    phaseA2_exec C setObjW hw y₁ (r := .set N xs D) (a := a) y₁f y₁beta y₁half y₁one y₁dg rfl
      (by rw [y₁mem, y₁pa]; exact ha) (by rw [y₁mem, y₁q]; exact hreq)
      (by rw [← hal']; exact hfit.of_le (by omega))
  have hyA : ExecWithin w (phaseA C setObjW) x y₂ (timeA C (.set N xs D)) :=
    (hy₁.seq hy₂).mono (by rw [htm']; unfold tA1; omega)
  have keep₂ : ∀ j : Fin (40 + bkB C setObjW), j.val < 16 → j.val ≠ 4 → y₂.regs j = y₁.regs j := by
    intro j hj h4
    refine hkeep₂ j (by omega) ?_ ?_ ?_ ?_ ?_ <;>
    · intro e; subst e; simp at hj h4
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hΛ hK hlo₂ hhi₂
  have y₂low : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, y₁mem]
  have y₂pch : y₂.regs pch = x.mem (p + 6) := by rw [keep₂ pch (by simp) (by simp), y₁pch]
  have y₂pmu : y₂.regs pmu = x.mem (p + 5) := by rw [keep₂ pmu (by simp) (by simp), y₁pmu]
  have y₂cnt : y₂.regs cnt = (minSel (brKey O (.set N xs D)) acc).length := by
    rw [keep₂ cnt (by simp) (by simp), y₁cnt, hcnt]
  have y₂zero : y₂.regs zero = 0 := by rw [keep₂ zero (by simp) (by simp), y₁zero]
  have y₂one : y₂.regs one = 1 := by rw [keep₂ one (by simp) (by simp), y₁one]
  have hch₁ : MatchChainAt w y₂.mem (y₂.regs pch) (minSel (brKey O (.set N xs D)) acc) F₁ := by
    rw [y₂pch]; exact (hch.mono_mem y₂low).mono hlo₂
  have hmu₁ : acc ≠ [] → ∃ μ, WordListAt w y₂.mem (y₂.regs pmu) μ F₁ ∧
      (∀ z ∈ acc, μ ≤ brKey O (.set N xs D) z) ∧ ∃ z ∈ acc, brKey O (.set N xs D) z = μ := by
    intro hne
    obtain ⟨μ, hμ, hle, hex⟩ := hmu hne
    exact ⟨μ, by rw [y₂pmu]; exact (hμ.mono_mem y₂low).mono hlo₂, hle, hex⟩
  have hml : (minSel (brKey O (.set N xs D)) acc).length ≤ i := by
    have := length_minSel_le (key := brKey O (.set N xs D)) acc
    rw [← hlen]
    exact this
  have hmlf : (minSel (brKey O (.set N xs D)) acc).length + 1 ≤ f := by omega
  have hfc : Fits w ((minSel (brKey O (.set N xs D)) acc).length + 1) :=
    hfit.of_le (le_trans hmlf (Nat.le_add_right _ _))
  -- Phase B
  obtain ⟨y₃, hy₃, hμ₃, hch₃, hcnt₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ :=
    phaseB_exec C setObjW hw y₂ (key := brKey O (.set N xs D)) (acc := acc) (Λ := a.get N) hF₁
      y₂zero y₂one y₂cnt hch₁ hmu₁ hΛ hK hfc (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hμ₃ hch₃ hlo₃ hhi₃
  have keep₃ : ∀ j : Fin (40 + bkB C setObjW), j.val < 19 → j.val ≠ 4 → y₃.regs j = y₂.regs j := by
    intro j hj h4
    refine hkeep₃ j (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · intro e; subst e; simp at hj h4
  have y₃pbs : y₃.regs pbs = x.mem (p + 3) := by
    rw [keep₃ pbs (by simp) (by simp), keep₂ pbs (by simp) (by simp), y₁pbs]
  have y₃ii : y₃.regs ii = i := by
    rw [keep₃ ii (by simp) (by simp), keep₂ ii (by simp) (by simp), y₁ii, hi]
  have y₃q : y₃.regs q = Q := by
    rw [keep₃ q (by simp) (by simp), keep₂ q (by simp) (by simp), y₁q]
  have y₃zero : y₃.regs zero = 0 := by rw [keep₃ zero (by simp) (by simp), y₂zero]
  have y₃one : y₃.regs one = 1 := by rw [keep₃ one (by simp) (by simp), y₂one]
  have y₃dg : y₃.regs dg = (Req.set N xs D).deg := by
    rw [keep₃ dg (by simp) (by simp), keep₂ dg (by simp) (by simp), y₁dg]
  have y₃beta : y₃.regs beta = radix w := by
    rw [keep₃ beta (by simp) (by simp), keep₂ beta (by simp) (by simp), y₁beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [keep₃ half (by simp) (by simp), keep₂ half (by simp) (by simp), y₁half]
  have y₃pf : y₃.regs pf = p := by
    rw [keep₃ pf (by simp) (by simp), keep₂ pf (by simp) (by simp), y₁pf]
  have y₃pa : y₃.regs pa = Pa := by
    rw [keep₃ pa (by simp) (by simp), keep₂ pa (by simp) (by simp), y₁pa]
  have y₃low : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hmem₃ c (by omega), y₂low c hc]
  have y₃len : y₃.mem (x.mem (p + 3)) = ys.length := by rw [y₃low _ (by omega), hlenY]
  have fi : Fits w (i + 1) := hfit.of_le (by rw [hal]; omega)
  have hreq₃ : CoReqAt w y₃.mem Q (.set N xs D) F₂ := (hreq.mono_mem y₃low).mono (by omega)
  have hys₃ : SetInstListAt w y₃.mem (x.mem (p + 3)) ys F₂ := (hys.mono_mem y₃low).mono (by omega)
  unfold program
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hyA ?_)
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  rw [setCoResume_trans_eq]
  by_cases hnx : i + 1 < ys.length
  · -- the next class
    rw [dite_eq_left hnx]
    wram_exec [y₃pbs, y₃len, y₃ii, y₃one, hnx]
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₃.mem := by subst hz₃; rfl
    obtain ⟨y₄, hy₄, hY₄, hfr₄, hmem₄, hkeep₄⟩ :=
      transNext_exec C z₃ (x := xs) (D := D) (ys := ys) (i := i) (acc' := a.get N :: acc)
        (F := F₂) (Qa := Q) (Ysa := x.mem (p + 3))
        (by subst hz₃; wram_simp [hF₂]) (by subst hz₃; wram_simp [y₃zero])
        (by subst hz₃; wram_simp [y₃one]) (by subst hz₃; wram_simp [y₃q])
        (by rw [em₃]; exact hreq₃) (by subst hz₃; wram_simp [y₃pbs]) (by rw [em₃]; exact hys₃)
        (by subst hz₃; wram_simp [y₃ii]) hnx (by rw [List.length_cons, hlen])
        (by rw [em₃]; obtain ⟨μ', h₁, h₂, h₃⟩ := hμ₃; exact ⟨μ', by subst hz₃; wram_simp; exact h₁,
          h₂, h₃⟩)
        (by rw [em₃]; subst hz₃; wram_simp; exact hch₃) (by subst hz₃; wram_simp; exact hcnt₃)
        (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hy₄ ⟨by rw [htm]; unfold tB tNext at *; omega, hY₄,
      by rw [hfr₄]; omega,
      by rw [hfr₄, hal]; omega, fun c hc => by rw [hmem₄ c (by omega), em₃, y₃low c hc], ?_, ?_,
      ?_, ?_⟩
    · rw [hkeep₄ pf (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃pf]
    · rw [hkeep₄ pa (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃pa]
    · rw [hkeep₄ beta (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃beta]
    · rw [hkeep₄ half (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃half]
  · -- the end of the transitive case
    rw [dite_eq_right hnx]
    wram_exec [y₃pbs, y₃len, y₃ii, y₃one, hnx]
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₃.mem := by subst hz₃; rfl
    obtain ⟨y₄, hy₄, hY₄, hlo₄, hhi₄, hmem₄, hkeep₄⟩ :=
      phaseFinal_exec C setObjW hw z₃ (F := F₂) (M := (Req.set N xs D).deg)
        (l := minSel (brKey O (.set N xs D)) (a.get N :: acc)) (S := setStateRep O)
        (by subst hz₃; wram_simp [hF₂]) (by subst hz₃; wram_simp [y₃one])
        (by subst hz₃; wram_simp [y₃beta]) (by subst hz₃; wram_simp [y₃half])
        (by subst hz₃; wram_simp [y₃dg]) (by rw [em₃]; subst hz₃; wram_simp; exact hch₃)
        (by subst hz₃; wram_simp; exact hcnt₃) (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hy₄ ⟨by rw [htm]; unfold tB at *; omega, hY₄, by omega,
      by rw [hal]; omega, fun c hc => by rw [hmem₄ c (by omega), em₃, y₃low c hc], ?_, ?_, ?_,
      ?_⟩
    · rw [hkeep₄ pf (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃pf]
    · rw [hkeep₄ pa (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃pa]
    · rw [hkeep₄ beta (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃beta]
    · rw [hkeep₄ half (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₃half]

end TransResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
