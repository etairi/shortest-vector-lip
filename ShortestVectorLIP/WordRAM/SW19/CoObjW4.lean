import ShortestVectorLIP.WordRAM.SW19.CoObjW3

/-!
# [SW19, Theorem 17] on the word RAM: the transitions of CL_Object (M9, W6)

`ObjEntW` (the state `ent N X D i accRev`: the answer to entry `i` read at `N` and pushed on the
chain; the request of entry `i + 1` with the frame `[5, 1, →r, i + 1, →chain]`, or `ObjFinW` after
the last entry), `ObjResumeW` (the resumption: dispatch on the kind, cell `1` of the frame), and
**`objTrans sf : ProcTrans 5 (objCo O)`**, parametric in the set-final program `sf : ObjSetFin O`.
It proves no numbered statement of [SW19] or of the paper.

## Costs (instructions and cells)

* start: `ObjStartW.startTime = 60`;
* resume `final N`, `iterInt N _`, `iterSet N _`: `getCost N + 65` (`getCost N` the cost of
  `AnsGetW` at `N`);
* resume `ent N X D i acc` with the answer `a`: `getCost N + 70`, plus, after the last entry
  (`i + 1 = |entries X|`), `ObjFinW.time sf X Λs D` with `Λs = (a.get N :: acc).reverse`
  (`10 |Λs| + 2 + |Λs| + 40`, plus `sf.time l Λs D` for a set `X = .set l`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

/-- The entries of a stored tuple or set. -/
theorem objEntries_at {w : ℕ} {m : ℕ → ℕ} {N p f : ℕ} {X : HFObj N} (h : HFObjAt w m p X f)
    (hpos : 0 < (objEntries X).length) :
    p + 1 + (objEntries X).length < f ∧ m (p + 1) = (objEntries X).length ∧
      ∀ j (hj : j < (objEntries X).length), HFObjAt w m (m (p + 2 + j)) (objEntries X)[j] f := by
  cases h with
  | vertex v => simp [objEntries] at hpos
  | coset ρ S => simp [objEntries] at hpos
  | tuple l hp ht hl he => exact ⟨hp, hl, he⟩
  | set l hp ht hl he => exact ⟨hp, hl, he⟩

namespace ObjEntW

open ObjW

variable {O : MembershipOracle} (sf : ObjSetFin O)

/-- `AnsGetW` in its bank. -/
def getCode : Code .standard (7 + (24 + bkO sf)) := AnsGetW.program.rename (gbank sf)

/-- **The resumption of `ent N X D i acc`** (`→r` in `v`). -/
def code : Code .standard (7 + (24 + bkO sf)) := ram[
  q ← v; t ← coPa + three; ix ← *t; t ← t + one; ch ← *t;
  t ← q + one; n ← *t; t ← t + one; px ← *t; t ← t + one; pd ← *t;
  gPa ← coPb; gNd ← n; gFr ← coFr; ⟪getCode sf⟫; lam ← gRes; coFr ← gFr;
  u ← coFr; *u ← lam; t ← u + one; *t ← ch; ch ← u; coFr ← t + one;
  ix ← ix + one; t ← px + one; len ← *t;
  if ix = len then [ ⟪ObjFinW.code sf⟫ ]
  else [ t ← t + one; t ← t + ix; v ← *t;
    rq ← coFr; *rq ← five; t ← rq + one; *t ← n; t ← t + one; *t ← v; t ← t + one; *t ← pd;
    fr ← t + one; *fr ← five; t ← fr + one; *t ← one; t ← t + one; *t ← q; t ← t + one;
    *t ← ix; t ← t + one; *t ← ch;
    coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
    coFr ← t + one ] ]

/-- The bound on its instructions and cells. -/
def time {N : ℕ} (X : HFObj N) (D : LCoset N) (i : ℕ) (acc : List (LCoset N)) (a : Ans) : ℕ :=
  getCost N + 50 +
    if i + 1 < (objEntries X).length then 0 else ObjFinW.time sf X (a.get N :: acc).reverse D

set_option maxHeartbeats 16000000 in
/-- **The resumption of `ent N X D i acc` on the word RAM**: the outcome record of
`objResume O (.ent N X D i acc) a`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (24 + bkO sf))) {f N P Q : ℕ} {X : HFObj N}
    {D : LCoset N} {i : ℕ} {acc : List (LCoset N)} {a : Ans} (hf : x.regs coFr = f)
    (hP : x.regs coPa = P) (hv : x.regs v = Q) (hQ : x.mem (P + 2) = Q) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hzero : x.regs zero = 0) (hthree : x.regs three = 3)
    (hfive : x.regs five = 5) (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hs : ObjStateAt w x.mem P (.ent N X D i acc) f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + time sf X D i acc a)) :
    ∃ y, ExecWithin w (code sf) x y (time sf X D i acc a) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes) (objResume O (.ent N X D i acc) a)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + time sf X D i acc a ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨A, hA⟩ : ∃ p, x.regs coPb = p := ⟨_, rfl⟩
  obtain ⟨hPf, -, -, hreq, hI, hi, hacc, hch⟩ := hs
  rw [hQ] at hreq
  obtain ⟨CH, hCH⟩ : ∃ p, x.mem (P + 4) = p := ⟨_, rfl⟩
  rw [hCH] at hch
  have hreq0 := hreq
  obtain ⟨hQf, -, hN, hXf, hDf⟩ := hreq
  obtain ⟨PX, hPX⟩ : ∃ p, x.mem (Q + 2) = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.mem (Q + 3) = p := ⟨_, rfl⟩
  have hX : HFObjAt w x.mem PX X f := by rw [← hPX]; exact hXf
  have hD : LCosetAt w x.mem PD D f := by rw [← hPD]; exact hDf
  have hN' : x.mem (Q + 1) = N := hN
  obtain ⟨hPXf, hlenX, hentX⟩ := objEntries_at hX (by omega)
  obtain ⟨T, hT⟩ : ∃ t, (objEntries X).length = t := ⟨_, rfl⟩
  rw [hT] at hlenX hi hPXf
  obtain ⟨dg1, dg2, dg3, dg4⟩ := groles (sf := sf)
  have hget : getCost N = AnsGetW.time N + (N + 5) := rfl
  have fP : Fits w (P + 3 + 1) := hfit.of_le (by unfold time; omega)
  have fP3 : Fits w (P + 3) := hfit.of_le (by unfold time; omega)
  have fQ : Fits w (Q + 1 + 1 + 1) := hfit.of_le (by unfold time; omega)
  have fQ1 : Fits w (Q + 1) := hfit.of_le (by unfold time; omega)
  have fQ2 : Fits w (Q + 1 + 1) := hfit.of_le (by unfold time; omega)
  unfold code
  wram_exec [hA, hv, hf, hP, hthree, hone, hI, hCH, hN', hPX, hPD,
    show P + 3 + 1 = P + 4 by omega]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁fr : z₁.regs gFr = f := by subst hz₁; wram_simp
  have z₁nd : z₁.regs gNd = N := by subst hz₁; wram_simp
  have z₁a : CoAnsAt w z₁.mem (z₁.regs gPa) a f := by
    rw [em₁, show z₁.regs gPa = A by subst hz₁; wram_simp, ← hA]; exact ha
  wram_call (AnsGetW.exec (z₁.comap (gbank sf)) (M := N) (a := a) (f := f) z₁fr z₁nd z₁a
      (hfit.of_le (by unfold time getCost; rw [getCost_alloc]; omega)))
    renamed (obank_injective sf _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (24 + bkO sf)), r.val < 31 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => obank_ne sf _ j r hr
  obtain ⟨L, hL⟩ : ∃ p, u₁.regs gRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs gFr = p := ⟨_, rfl⟩
  have hΛ₁ : LCosetAt w u₁.mem L (a.get N) F₁ := by rw [← hL, ← hF₁]; exact hout₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + (N + 5) := by rw [← hF₁, ← getCost_alloc]; exact hhi₁
  have hlow : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp [hone]
  have u₁two : u₁.regs two = 2 := by rw [k₁ two (by simp)]; subst hz₁; wram_simp [htwo]
  have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁five : u₁.regs five = 5 := by rw [k₁ five (by simp)]; subst hz₁; wram_simp [hfive]
  have u₁n : u₁.regs n = N := by rw [k₁ n (by simp)]; subst hz₁; wram_simp
  have u₁q : u₁.regs q = Q := by rw [k₁ q (by simp)]; subst hz₁; wram_simp
  have u₁px : u₁.regs px = PX := by rw [k₁ px (by simp)]; subst hz₁; wram_simp
  have u₁pd : u₁.regs pd = PD := by rw [k₁ pd (by simp)]; subst hz₁; wram_simp
  have u₁ix : u₁.regs ix = i := by rw [k₁ ix (by simp)]; subst hz₁; wram_simp
  have u₁ch : u₁.regs ch = CH := by rw [k₁ ch (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs coBeta = x.regs coBeta := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp
  have u₁half : u₁.regs coHalf = x.regs coHalf := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  have hlenX₁ : u₁.mem (PX + 1) = T := by rw [hlow _ (by omega), hlenX]
  have hchL : MatchChainAt w u₁.mem CH acc F₁ := (hch.mono_mem hlow).mono hlo₁'
  have fF : Fits w (F₁ + 1 + 1) := hfit.of_le (by unfold time getCost; rw [getCost_alloc]; omega)
  have fi : Fits w (i + 1) := hfit.of_le (by unfold time getCost; rw [getCost_alloc]; omega)
  have fX1 : Fits w (PX + 1) := hfit.of_le (by unfold time getCost; rw [getCost_alloc]; omega)
  by_cases hlast : i + 1 = T
  · -- after the last entry
    have hnl : ¬(i + 1 < (objEntries X).length) := by omega
    have e : objResume O (.ent N X D i acc) a = objAfter O N X D (a.get N :: acc).reverse := by
      rw [objResume, dite_eq_right hnl]
    rw [e]
    have ht : time sf X D i acc a = AnsGetW.time N + (N + 5) + 50 +
        ObjFinW.time sf X (a.get N :: acc).reverse D := by
      unfold time getCost; rw [getCost_alloc, ite_eq_right hnl]
    rw [ht] at hfit ⊢
    wram_exec [hL, hF₁, u₁one, u₁ch, u₁ix, u₁px, hlenX₁, hlast]
    refine WP.name fun z₂ hz₂ => ?_
    have z₂low : ∀ c < F₁, z₂.mem c = u₁.mem c := fun c hc => by subst hz₂; wram_simp
    have z₂F : z₂.mem F₁ = L := by subst hz₂; wram_simp
    have z₂F1 : z₂.mem (F₁ + 1) = CH := by subst hz₂; wram_simp [u₁ch]
    have z₂low' : ∀ c < f, z₂.mem c = x.mem c := fun c hc => by
      rw [z₂low c (by omega), hlow c hc]
    have hacc' : MatchChainAt w z₂.mem F₁ (a.get N :: acc) (F₁ + 1 + 1) := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [z₂F]; exact (hΛ₁.mono_mem z₂low).mono (by omega)
      · rw [z₂F1]; exact (hchL.mono_mem z₂low).mono (by omega)
    wram_call (ObjFinW.exec sf hw z₂ (F := F₁ + 1 + 1) (N := N) (PX := PX) (Q := Q) (PD := PD)
        (CH := F₁) (X := X) (D := D) (acc := a.get N :: acc)
        (by subst hz₂; wram_simp) (by subst hz₂; wram_simp) hacc'
        (by subst hz₂; wram_simp; simp [hacc]; omega) (by simp)
        (by subst hz₂; wram_simp [u₁px])
        (((show CoReqField w x.mem PX (.obj N X D) f from hX).mono_mem z₂low').mono (by omega))
        (by simp [hacc]; omega)
        (by subst hz₂; wram_simp [u₁q])
        ((hreq0.mono_mem z₂low').mono (by omega))
        (by subst hz₂; wram_simp [u₁n]) (by subst hz₂; wram_simp [u₁pd])
        ((hD.mono_mem z₂low').mono (by omega))
        (by subst hz₂; wram_simp [u₁one]) (by subst hz₂; wram_simp [u₁two])
        (by subst hz₂; wram_simp [u₁zero]) (by subst hz₂; wram_simp [u₁five])
        (by subst hz₂; wram_simp [u₁beta, hbeta]) (by subst hz₂; wram_simp [u₁half, hhalf])
        (hfit.of_le (by omega)))
      with y₂ ⟨hout₂, hlo₂, hhi₂, hmem₂, henv₂, hbeta₂, hhalf₂⟩
    refine ⟨by omega, hout₂, by omega, by omega, fun c hc => ?_, ?_, ?_, ?_⟩
    · rw [hmem₂ c (by omega), z₂low' c hc]
    · rw [henv₂]; subst hz₂; wram_simp [u₁env]
    · rw [hbeta₂]; subst hz₂; wram_simp [u₁beta]
    · rw [hhalf₂]; subst hz₂; wram_simp [u₁half]
  · -- the next entry
    have hnx : i + 1 < (objEntries X).length := by omega
    have e : objResume O (.ent N X D i acc) a =
        .call (.obj N ((objEntries X)[i + 1]'hnx) D) (.ent N X D (i + 1) (a.get N :: acc)) := by
      rw [objResume, dite_eq_left hnx]
    rw [e]
    have ht : time sf X D i acc a = AnsGetW.time N + (N + 5) + 50 := by
      unfold time getCost; rw [getCost_alloc, ite_eq_left hnx]
    rw [ht] at hfit ⊢
    obtain ⟨E, hE⟩ : ∃ p, u₁.mem (PX + 1 + 1 + (i + 1)) = p := ⟨_, rfl⟩
    have hEo : HFObjAt w u₁.mem E ((objEntries X)[i + 1]'hnx) f := by
      have := (hentX (i + 1) hnx).mono_mem hlow
      rwa [← hlow (PX + 2 + (i + 1)) (by omega),
        show PX + 2 + (i + 1) = PX + 1 + 1 + (i + 1) by omega, hE] at this
    have fE1 : Fits w (PX + 1 + 1) := hfit.of_le (by omega)
    have fE2 : Fits w (PX + 1 + 1 + (i + 1)) := hfit.of_le (by omega)
    have fG : ∀ j ≤ 14, Fits w (F₁ + 1 + 1 + j) := fun j hj => hfit.of_le (by omega)
    have g₁ : Fits w (F₁ + 1 + 1 + 1) := fG 1 (by omega)
    have g₂ : Fits w (F₁ + 1 + 1 + 1 + 1) := fG 2 (by omega)
    have g₃ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1) := fG 3 (by omega)
    have g₄ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1) := fG 4 (by omega)
    have g₅ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fG 5 (by omega)
    have g₆ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fG 6 (by omega)
    have g₇ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fG 7 (by omega)
    have g₈ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fG 8 (by omega)
    have g₉ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fG 9 (by omega)
    have g₁₀ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fG 10 (by omega)
    have g₁₁ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
      fG 11 (by omega)
    have g₁₂ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
      fG 12 (by omega)
    have hnl : ¬(i + 1 = T) := hlast
    wram_exec [hL, hF₁, u₁one, u₁ch, u₁ix, u₁px, hlenX₁, hnl, hE, u₁five, u₁n, u₁pd, u₁q,
      u₁zero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hlow c hc,
      by wram_simp [u₁env], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show CoReqAt w _ _ (.obj N ((objEntries X)[i + 1]'hnx) D) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show CoReqField w _ _ (.obj N ((objEntries X)[i + 1]'hnx) D) _
        wram_simp
        exact ((show CoReqField w u₁.mem E (.obj N ((objEntries X)[i + 1]'hnx) D) f from
          hEo).mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ D _
        wram_simp
        exact ((hD.mono_mem hlow).mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · show ObjStateAt w _ _ (.ent N X D (i + 1) (a.get N :: acc)) _
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, by wram_simp, hnx,
        by simp [hacc], ?_⟩
      · wram_simp
        exact (((hreq0.mono_mem hlow).mono_mem fun c hc => by sw19co_upd)).mono (by omega)
      · wram_simp
        refine ⟨by omega, ?_, ?_⟩
        · sw19co_upd
          rw [Function.update_self]
          exact (hΛ₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
        · sw19co_upd
          rw [Function.update_self]
          exact (hchL.mono_mem fun c hc => by sw19co_upd).mono (by omega)

end ObjEntW

/-! ### The resumption -/

namespace ObjResumeW

open ObjW

variable {O : MembershipOracle} (sf : ObjSetFin O)

/-- **The resumption of CL_Object**: the constants, the kind (cell `1`) and cell `2` of the frame,
then the resumption of the kind. -/
def code : Code .standard (7 + (24 + bkO sf)) := ram[
  one ← #1; two ← #2; zero ← #0; five ← #5; three ← #3; four ← #4;
  t ← coPa + one; kd ← *t; t ← t + one; v ← *t;
  if kd = zero then [ ⟪ObjFinalW.code sf⟫ ]
  else [ if kd = one then [ ⟪ObjEntW.code sf⟫ ]
    else [ if kd = two then [ rtg ← two; ⟪ObjIterW.code sf⟫ ]
      else [ rtg ← four; ⟪ObjIterW.code sf⟫ ] ] ] ]

/-- **The bound on the instructions and cells of the resumption.** -/
def time : ObjSt → Ans → ℕ
  | .final N, _ => ObjFinalW.time N + 20
  | .ent _ X D i acc, a => ObjEntW.time sf X D i acc a + 20
  | .iterInt N _, _ => ObjIterW.time N + 20
  | .iterSet N _, _ => ObjIterW.time N + 20

set_option maxHeartbeats 16000000 in
/-- **The resumption of CL_Object on the word RAM**, in the shape of `ProcTrans.exec_resume`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (24 + bkO sf))) {f : ℕ} {s : ObjSt} {a : Ans}
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hs : ObjStateAt w x.mem (x.regs coPa) s f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + time sf s a)) :
    CitedRun w (code sf) x coFr [coEnv, coBeta, coHalf] f (time sf s a)
      fun y => GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes) (objResume O s a)
        (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs coPa = p := ⟨_, rfl⟩
  rw [hP] at hs
  obtain ⟨A, hA⟩ : ∃ p, x.regs coPb = p := ⟨_, rfl⟩
  rw [hA] at ha
  have f5 : Fits w 5 := hfit.of_le (by cases s <;> simp only [time] <;> omega)
  have fP : Fits w (P + 1 + 1) := hfit.of_le (by
    have := hs.tag.1; cases s <;> simp only [time] <;> omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by
    have := hs.tag.1; cases s <;> simp only [time] <;> omega)
  show ∃ y, ExecWithin w (code sf) x y _ ∧ _
  unfold code
  cases s with
  | final N =>
    obtain ⟨-, -, h1, h2⟩ := hs
    wram_exec [hP, h1, h2]
    refine WP.name fun z hz => ?_
    have em : z.mem = x.mem := by subst hz; rfl
    wram_call (ObjFinalW.exec sf z (f := f) (N := N) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by rw [em, show z.regs coPb = A by subst hz; wram_simp [hA]]; exact ha)
        (hfit.of_le (by simp only [time]; omega)))
      with y ⟨hout, hlo, hhi, hmem, he, hb, hh⟩
    refine ⟨by simp only [time]; omega, hout, hlo, by simp only [time]; omega,
      fun c hc => by rw [hmem c hc, em], ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [he]; subst hz; wram_simp
    · rw [hb]; subst hz; wram_simp
    · rw [hh]; subst hz; wram_simp
  | ent N X D i acc =>
    have hs0 := hs
    obtain ⟨-, -, h1, -, -, -, -, -⟩ := hs
    obtain ⟨Q, hQ⟩ : ∃ q, x.mem (P + 2) = q := ⟨_, rfl⟩
    have hne : ¬((1 : ℕ) = 0) := by omega
    wram_exec [hP, h1, hQ, hne]
    refine WP.name fun z hz => ?_
    have em : z.mem = x.mem := by subst hz; rfl
    wram_call (ObjEntW.exec sf hw z (f := f) (N := N) (P := P) (Q := Q) (X := X) (D := D)
        (i := i) (acc := acc) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by rw [em]; exact hQ) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; wram_simp [hbeta]) (by subst hz; wram_simp [hhalf])
        (by rw [em]; exact hs0)
        (by rw [em, show z.regs coPb = A by subst hz; wram_simp [hA]]; exact ha)
        (hfit.of_le (by simp only [time]; omega)))
      with y ⟨hout, hlo, hhi, hmem, he, hb, hh⟩
    refine ⟨by simp only [time]; omega, hout, hlo, by simp only [time]; omega,
      fun c hc => by rw [hmem c hc, em], ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [he]; subst hz; wram_simp
    · rw [hb]; subst hz; wram_simp
    · rw [hh]; subst hz; wram_simp
  | iterInt N rest =>
    have hs0 := hs
    obtain ⟨-, -, h1, h2, -⟩ := hs
    have hne0 : ¬((2 : ℕ) = 0) := by omega
    have hne1 : ¬((2 : ℕ) = 1) := by omega
    wram_exec [hP, h1, h2, hne0, hne1]
    refine WP.name fun z hz => ?_
    have em : z.mem = x.mem := by subst hz; rfl
    wram_call (ObjIterW.exec_int sf z (f := f) (N := N) (P := P) (rest := rest) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by rw [em]; exact hs0)
        (by rw [em, show z.regs coPb = A by subst hz; wram_simp [hA]]; exact ha)
        (hfit.of_le (by simp only [time]; omega)))
      with y ⟨hout, hlo, hhi, hmem, he, hb, hh⟩
    refine ⟨by simp only [time]; omega, hout, hlo, by simp only [time]; omega,
      fun c hc => by rw [hmem c hc, em], ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [he]; subst hz; wram_simp
    · rw [hb]; subst hz; wram_simp
    · rw [hh]; subst hz; wram_simp
  | iterSet N rest =>
    have hs0 := hs
    obtain ⟨-, -, h1, h2, -⟩ := hs
    have hne0 : ¬((3 : ℕ) = 0) := by omega
    have hne1 : ¬((3 : ℕ) = 1) := by omega
    have hne2 : ¬((3 : ℕ) = 2) := by omega
    wram_exec [hP, h1, h2, hne0, hne1, hne2]
    refine WP.name fun z hz => ?_
    have em : z.mem = x.mem := by subst hz; rfl
    wram_call (ObjIterW.exec_set sf z (f := f) (N := N) (P := P) (rest := rest) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp [h1]) (by subst hz; wram_simp)
        (by rw [em]; exact hs0)
        (by rw [em, show z.regs coPb = A by subst hz; wram_simp [hA]]; exact ha)
        (hfit.of_le (by simp only [time]; omega)))
      with y ⟨hout, hlo, hhi, hmem, he, hb, hh⟩
    refine ⟨by simp only [time]; omega, hout, hlo, by simp only [time]; omega,
      fun c hc => by rw [hmem c hc, em], ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [he]; subst hz; wram_simp
    · rw [hb]; subst hz; wram_simp
    · rw [hh]; subst hz; wram_simp

end ObjResumeW

/-! ### The transitions of CL_Object -/

/-- **The transitions of CL_Object** (procedure `5`), for the oracle `O`, parametric in the
set-final program `sf` (the step after the entries of a set): the start `ObjStartW` and the
resumption `ObjResumeW`, on the states `ObjStateAt`. -/
def objTrans {O : MembershipOracle} (sf : ObjSetFin O) : ProcTrans 5 (objCo O) where
  StateAt := objStateRep O
  state_tag := fun h => ObjStateAt.tag h
  rk := 24 + ObjW.bkO sf
  startCode := ObjStartW.startCode
  resumeCode := ObjResumeW.code sf
  startTime := fun _ _ => ObjStartW.startTime
  resumeTime := fun _ s a => ObjResumeW.time sf s a
  exec_start := fun {w} x {f} {q} hq _ _ _ hf hreq hfit => by
    cases q with
    | obj N X D => exact ObjStartW.exec x hf hreq hfit
    | point N v D => simp [Req.rank] at hq
    | diag n A D => simp [Req.rank] at hq
    | int N T D => simp [Req.rank] at hq
    | hyper N y D => simp [Req.rank] at hq
    | set N y D => simp [Req.rank] at hq
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf hs ha hfit =>
    ObjResumeW.exec sf hw x hbeta hhalf hf hs ha hfit

/-- The start time of CL_Object. -/
theorem objTrans_startTime {O : MembershipOracle} (sf : ObjSetFin O) (w : ℕ) (q : Req) :
    (objTrans sf).startTime w q = 60 :=
  rfl

/-- The resumption time of CL_Object. -/
theorem objTrans_resumeTime {O : MembershipOracle} (sf : ObjSetFin O) (w : ℕ) (s : ObjSt)
    (a : Ans) : (objTrans sf).resumeTime w s a = ObjResumeW.time sf s a :=
  rfl

end ShortestVectorLIP.WordRAM.SW19W
