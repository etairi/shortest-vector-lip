import ShortestVectorLIP.WordRAM.SW19.CoObjW2

/-!
# [SW19, Theorem 17] on the word RAM: CL_Object after its entries (M9, W6)

`ObjFinW`: after the answer to the last entry of a tuple or a set, the chain of the answers (most
recent first) becomes the array `Λs` of the answers in order (`revLoop`, written once at the
frontier), and CL_Object continues with the iterated instance of CL_Int on `Λs` (a tuple: the
request `[2, N, →Λs[0], →Δρ]` and the frame `[5, 2, N, →Λs, 1]`) or with the set-final program `sf`
(a set). It proves no numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

namespace ObjFinW

open ObjW

variable {O : MembershipOracle} (sf : ObjSetFin O)

/-- One cell of the array: the head of the chain into the slot `u - k`, then the next node. -/
def revBody : Code .standard (7 + (24 + bkO sf)) := ram[
  t ← u - k; v ← *ch; *t ← v; t ← ch + one; ch ← *t; k ← k + one ]

/-- The chain of the answers into the array, from its last slot `u` down. -/
def revLoop : Code .standard (7 + (24 + bkO sf)) := .loop (.lt k len) (revBody sf)

/-- The set-final program in its bank. -/
def setCode : Code .standard (7 + (24 + bkO sf)) := sf.code.rename (sbank sf)

/-- **After the entries** (the chain at `ch`, `|entries|` in `len`, `X` at `px`, the request at
`q`, `N` in `n`, `Δρ` at `pd`): the array of the answers, then the iterated instance of CL_Int
(a tuple) or the set-final program (a set). -/
def code : Code .standard (7 + (24 + bkO sf)) := ram[
  arr ← coFr; *arr ← len; u ← arr + len; k ← zero; ⟪revLoop sf⟫; t ← u + one; coFr ← t;
  tg ← *px;
  if tg = two then [
    t ← arr + one; v ← *t;
    rq ← coFr; *rq ← two; t ← rq + one; *t ← n; t ← t + one; *t ← v; t ← t + one; *t ← pd;
    fr ← t + one; *fr ← five; t ← fr + one; *t ← two; t ← t + one; *t ← n; t ← t + one;
    *t ← arr; t ← t + one; *t ← one;
    coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
    coFr ← t + one ]
  else [ sQ ← q; sArr ← arr; sBeta ← coBeta; sHalf ← coHalf; sFr ← coFr; ⟪setCode sf⟫;
    coRes ← sRes; coFr ← sFr ] ]

/-- The bound of the array loop for `t` answers. -/
def revTime (t : ℕ) : ℕ := t * 10 + 2

/-- The bound of the set-final program, `0` for a tuple. -/
def setPart {N : ℕ} : HFObj N → List (LCoset N) → LCoset N → ℕ
  | .set l, Λs, D => sf.time l Λs D
  | _, _, _ => 0

/-- **The bound on the instructions and cells after the entries.** -/
def time {N : ℕ} (X : HFObj N) (Λs : List (LCoset N)) (D : LCoset N) : ℕ :=
  revTime Λs.length + Λs.length + 40 + setPart sf X Λs D

/-! #### The array of the answers -/

/-- The invariant of the array loop after `j` cells (`z` the data before the loop, `F` the
frontier before the loop (the array), `U = F + |acc|` its last slot, `acc` the answers, most
recent first). -/
def RevInv {N : ℕ} (w : ℕ) (z : Data (7 + (24 + bkO sf))) (F U : ℕ) (acc : List (LCoset N))
    (j : ℕ) (y : Data (7 + (24 + bkO sf))) : Prop :=
  MatchChainAt w z.mem (y.regs ch) (acc.drop j) F ∧
    (∀ i (hi : i < j) (hia : i < acc.length), LCosetAt w z.mem (y.mem (U - i)) acc[i] F) ∧
    (∀ c, (c + j ≤ U ∨ U < c) → y.mem c = z.mem c) ∧
    ∀ r : Fin (7 + (24 + bkO sf)), r ≠ t → r ≠ v → r ≠ ch → r ≠ k → y.regs r = z.regs r

set_option maxHeartbeats 4000000 in
theorem rev_step {w N F : ℕ} {acc : List (LCoset N)} {z : Data (7 + (24 + bkO sf))}
    (hu : z.regs u = F + acc.length) (hone : z.regs one = 1)
    (hfit : Fits w (F + acc.length + 1)) (y : Data (7 + (24 + bkO sf)))
    (hy : RevInv sf w z F (F + acc.length) acc (y.regs k) y) (hlt : y.regs k < acc.length) :
    ∃ y', ExecWithin w (revBody sf) y y' 8 ∧
      RevInv sf w z F (F + acc.length) acc (y.regs k + 1) y' ∧ y'.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hch, hslots, hrest, hregs⟩ := hy
  obtain ⟨CH, hCH⟩ : ∃ p, y.regs ch = p := ⟨_, rfl⟩
  rw [hCH] at hch
  rw [List.drop_eq_getElem_cons hlt] at hch
  obtain ⟨hCHF, hhead, htail⟩ := hch
  have yu : y.regs u = F + acc.length := by rw [hregs u (by simp) (by simp) (by simp) (by simp), hu]
  have yone : y.regs one = 1 := by
    rw [hregs one (by simp) (by simp) (by simp) (by simp), hone]
  have hm0 : y.mem CH = z.mem CH := hrest CH (Or.inl (by omega))
  have hm1 : y.mem (CH + 1) = z.mem (CH + 1) := hrest (CH + 1) (Or.inl (by omega))
  have f1 : Fits w (F + acc.length - j) := hfit.of_le (by omega)
  have f2 : Fits w (CH + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold revBody
  wram_exec [hj, yu, yone, hCH, hm0, hm1]
  refine ⟨⟨?_, fun i hi hia => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
  · wram_simp
    exact htail
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne : F + acc.length - i ≠ F + acc.length - j := by omega
      wram_simp
      exact hslots i hi hia
    · wram_simp
      exact hhead
  · wram_simp
    exact hrest c (by omega)
  · wram_simp
    exact hregs r h₁ h₂ h₃ h₄

/-- The array of the answers is the stored list `acc.reverse`. -/
theorem lcosetListAt_rev {w N F F' : ℕ} {acc : List (LCoset N)} {z : Data (7 + (24 + bkO sf))}
    {m : ℕ → ℕ} (hslots : ∀ i (hia : i < acc.length),
      LCosetAt w z.mem (m (F + acc.length - i)) acc[i] F)
    (hlow : ∀ c < F, m c = z.mem c) (hF : m F = acc.length) (hF' : F + 1 + acc.length ≤ F') :
    LCosetListAt w m F acc.reverse F' := by
  refine ⟨by rw [List.length_reverse]; exact hF', by rw [hF, List.length_reverse], fun j hj => ?_⟩
  rw [List.length_reverse] at hj
  have h := hslots (acc.length - 1 - j) (by omega)
  rw [show F + acc.length - (acc.length - 1 - j) = F + 1 + j by omega] at h
  rw [List.getElem_reverse]
  exact (h.mono_mem hlow).mono (by omega)

set_option maxHeartbeats 16000000 in
/-- **After the entries on the word RAM**: from the chain of the answers `acc` (most recent first,
`|acc| = |entries X| > 0`), the outcome record of `objAfter O N X D acc.reverse`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (24 + bkO sf))) {F N PX Q PD CH : ℕ}
    {X : HFObj N} {D : LCoset N} {acc : List (LCoset N)} (hf : x.regs coFr = F)
    (hch : x.regs ch = CH) (hacc : MatchChainAt w x.mem CH acc F)
    (hlen : x.regs len = acc.length) (hpos : 0 < acc.length) (hpx : x.regs px = PX)
    (hX : HFObjAt w x.mem PX X F) (hent : (objEntries X).length = acc.length)
    (hq : x.regs q = Q) (hreq : CoReqAt w x.mem Q (.obj N X D) F) (hn : x.regs n = N)
    (hpd : x.regs pd = PD) (hD : LCosetAt w x.mem PD D F) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hzero : x.regs zero = 0) (hfive : x.regs five = 5)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hfit : Fits w (F + time sf X acc.reverse D)) :
    ∃ y, ExecWithin w (code sf) x y (time sf X acc.reverse D) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes) (objAfter O N X D acc.reverse)
        (y.regs coFr) ∧
      F ≤ y.regs coFr ∧ y.regs coFr ≤ F + time sf X acc.reverse D ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨T, hT⟩ : ∃ t, acc.length = t := ⟨_, rfl⟩
  have ht : time sf X acc.reverse D = T * 10 + 2 + T + 40 + setPart sf X acc.reverse D := by
    unfold time revTime; rw [List.length_reverse, hT]
  rw [ht] at hfit ⊢
  rw [hT] at hlen hpos hent
  have fT : Fits w (F + T) := hfit.of_le (by omega)
  have fT1 : Fits w (F + T + 1) := hfit.of_le (by omega)
  unfold code
  wram_exec [hf, hlen, hzero]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁u : x₁.regs u = F + acc.length := by subst hx₁; wram_simp; omega
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [hone]
  have x₁k : x₁.regs k = 0 := by subst hx₁; wram_simp
  have x₁len : x₁.regs len = T := by subst hx₁; wram_simp [hlen]
  have x₁ch : x₁.regs ch = CH := by subst hx₁; wram_simp [hch]
  have x₁mem : ∀ c, c ≠ F → x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have x₁F : x₁.mem F = T := by subst hx₁; wram_simp
  have hinv₀ : RevInv sf w x₁ F (F + acc.length) acc (x₁.regs k) x₁ := by
    rw [x₁k]
    refine ⟨?_, fun i hi => absurd hi (by omega), fun c _ => rfl, fun r _ _ _ _ => rfl⟩
    show MatchChainAt w x₁.mem (x₁.regs ch) (acc.drop 0) F
    rw [x₁ch, List.drop_zero]
    exact hacc.mono_mem fun c hc => x₁mem c (by omega)
  obtain ⟨x₂, hx₂, ⟨x₂ch, x₂slots, x₂rest, x₂regs⟩, x₂k⟩ :=
    ExecWithin.loop_count (index := k) (limit := len) (body := revBody sf) (N := acc.length)
      (T := 8) (RevInv sf w x₁ F (F + acc.length) acc)
      (fun y hy => by
        rw [hy.2.2.2 len (by simp) (by simp) (by simp) (by simp), x₁len, hT])
      (rev_step sf x₁u x₁one (by rw [hT]; exact fT1)) (by rw [x₁k]; omega) hinv₀
  rw [x₁k, Nat.sub_zero, hT] at hx₂
  rw [hT] at x₂rest
  have x₁reg : ∀ r : Fin (7 + (24 + bkO sf)), r ≠ arr → r ≠ u → r ≠ k →
      x₁.regs r = x.regs r := by
    intro r h₁ h₂ h₃; subst hx₁; wram_simp
  have e₂ : ∀ r : Fin (7 + (24 + bkO sf)), r ≠ t → r ≠ v → r ≠ ch → r ≠ k → r ≠ arr → r ≠ u →
      x₂.regs r = x.regs r := fun r h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [x₂regs r h₁ h₂ h₃ h₄, x₁reg r h₅ h₆ h₄]
  have x₂u : x₂.regs u = F + T := by
    rw [x₂regs u (by simp) (by simp) (by simp) (by simp), x₁u, hT]
  have x₂arr : x₂.regs arr = F := by
    rw [x₂regs arr (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hf]
  have x₂px : x₂.regs px = PX := by
    rw [e₂ px (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpx]
  have x₂q : x₂.regs q = Q := by
    rw [e₂ q (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hq]
  have x₂n : x₂.regs n = N := by
    rw [e₂ n (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hn]
  have x₂pd : x₂.regs pd = PD := by
    rw [e₂ pd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpd]
  have x₂one : x₂.regs one = 1 := by
    rw [e₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have x₂two : x₂.regs two = 2 := by
    rw [e₂ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  have x₂zero : x₂.regs zero = 0 := by
    rw [e₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  have x₂five : x₂.regs five = 5 := by
    rw [e₂ five (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hfive]
  have x₂beta : x₂.regs coBeta = x.regs coBeta :=
    e₂ coBeta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have x₂half : x₂.regs coHalf = x.regs coHalf :=
    e₂ coHalf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have x₂env : x₂.regs coEnv = x.regs coEnv :=
    e₂ coEnv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have x₂low : ∀ c < F, x₂.mem c = x.mem c := fun c hc => by
    rw [x₂rest c (Or.inl (by omega)), x₁mem c (by omega)]
  have x₂low₁ : ∀ c < F, x₂.mem c = x₁.mem c := fun c hc => x₂rest c (Or.inl (by omega))
  have x₂F : x₂.mem F = T := by rw [x₂rest F (Or.inl (by omega)), x₁F]
  have hpxF : PX < F := by cases hX <;> omega
  have hlist : LCosetListAt w x₂.mem F acc.reverse (F + T + 1) :=
    lcosetListAt_rev sf (z := x₁) (fun i hia => x₂slots i hia hia)
      x₂low₁ (by rw [x₂F, hT]) (by omega)
  refine WP.of_execWithin hx₂ ?_
  cases X with
  | vertex v => simp [objEntries] at hent; omega
  | coset ρ S => simp [objEntries] at hent; omega
  | tuple l =>
    have htag : x₂.mem PX = 2 := by
      rw [x₂low PX hpxF]; cases hX with | tuple _ _ ht _ _ => exact ht
    have hsp : setPart sf (.tuple l) acc.reverse D = 0 := rfl
    rw [hsp] at hfit ⊢
    obtain ⟨Λ₀, rest, hcons⟩ : ∃ a r, acc.reverse = a :: r :=
      List.exists_cons_of_ne_nil (by
        rw [ne_eq, List.reverse_eq_nil_iff]; intro e; subst e; simp at hT; omega)
    have e : objAfter O N (.tuple l) D acc.reverse = .call (.int N Λ₀ D) (.iterInt N rest) := by
      show objIntIter N acc.reverse D = _
      rw [hcons]
      rfl
    rw [e]
    rw [hcons] at hlist
    obtain ⟨V, hV⟩ : ∃ p, x₂.mem (F + 1) = p := ⟨_, rfl⟩
    have hΛ₀ : LCosetAt w x₂.mem V Λ₀ (F + T + 1) := by
      have := hlist.2.2 0 (by simp)
      rwa [show F + 1 + 0 = F + 1 by omega, hV] at this
    have fE : ∀ i ≤ 14, Fits w (F + T + 1 + i) := fun i hi => hfit.of_le (by omega)
    have g₀ : Fits w (F + 1) := hfit.of_le (by omega)
    have g₁ : Fits w (F + T + 1 + 1) := fE 1 (by omega)
    have g₂ : Fits w (F + T + 1 + 1 + 1) := fE 2 (by omega)
    have g₃ : Fits w (F + T + 1 + 1 + 1 + 1) := fE 3 (by omega)
    have g₄ : Fits w (F + T + 1 + 1 + 1 + 1 + 1) := fE 4 (by omega)
    have g₅ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1) := fE 5 (by omega)
    have g₆ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 6 (by omega)
    have g₇ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 7 (by omega)
    have g₈ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 8 (by omega)
    have g₉ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 9 (by omega)
    have g₁₀ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 10 (by omega)
    have g₁₁ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 11 (by omega)
    have g₁₂ : Fits w (F + T + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
      fE 12 (by omega)
    wram_exec [x₂u, x₂px, htag, x₂two, x₂arr, x₂one, x₂n, x₂pd, x₂five, x₂zero, hV]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact x₂low c hc,
      by wram_simp [x₂env], by wram_simp [x₂beta], by wram_simp [x₂half]⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show CoReqAt w _ _ (.int N Λ₀ D) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show LCosetAt w _ _ Λ₀ _
        wram_simp
        exact (hΛ₀.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ D _
        wram_simp
        exact ((hD.mono_mem fun c hc => by sw19co_upd; exact x₂low c hc)).mono (by omega)
    · show ObjStateAt w _ _ (.iterInt N rest) _
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, Λ₀ :: rest, ?_,
        ?_, ?_⟩
      · wram_simp
        exact (hlist.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · wram_simp
        simp
      · wram_simp
        rfl
  | set l =>
    have htag : x₂.mem PX = 3 := by
      rw [x₂low PX hpxF]; cases hX with | set _ _ ht _ _ => exact ht
    have hsp : setPart sf (.set l) acc.reverse D = sf.time l acc.reverse D := rfl
    rw [hsp] at hfit ⊢
    have hl : l.length = T := hent
    have hne : ¬(3 = 2) := by omega
    obtain ⟨sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11⟩ := sroles (sf := sf)
    wram_exec [x₂u, x₂px, htag, x₂two, x₂arr, x₂q, x₂beta, x₂half, hne]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = x₂.mem := by subst hz₁; rfl
    have z₁fr : z₁.regs sFr = F + T + 1 := by subst hz₁; wram_simp [x₂one]
    have z₁beta : z₁.regs sBeta = radix w := by subst hz₁; wram_simp [x₂beta, hbeta]
    have z₁half : z₁.regs sHalf = w / 2 := by subst hz₁; wram_simp [x₂half, hhalf]
    have z₁q : CoReqAt w z₁.mem (z₁.regs sQ) (.obj N (.set l) D) (F + T + 1) := by
      rw [em₁, show z₁.regs sQ = Q by subst hz₁; wram_simp [x₂q]]
      exact (hreq.mono_mem fun c hc => x₂low c hc).mono (by omega)
    have z₁arr : LCosetListAt w z₁.mem (z₁.regs sArr) acc.reverse (F + T + 1) := by
      rw [em₁, show z₁.regs sArr = F by subst hz₁; wram_simp [x₂arr]]
      exact hlist
    wram_call (sf.exec (z₁.comap (sbank sf)) (N := N) (l := l) (Λs := acc.reverse) (D := D)
        hw z₁beta z₁half z₁fr z₁q z₁arr (by rw [List.length_reverse]; omega) (by omega)
        (hfit.of_le (by omega)))
      renamed (obank_injective sf _) with y₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
    have k₁ : ∀ r : Fin (7 + (24 + bkO sf)), r.val < 31 → y₁.regs r = z₁.regs r :=
      fun r hr => hframe₁ r fun j => obank_ne sf _ j r hr
    obtain ⟨RS, hRS⟩ : ∃ p, y₁.regs sRes = p := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs sFr = p := ⟨_, rfl⟩
    have hout₁' : GYieldAt coRep (objStateRep O) w y₁.mem RS
        (objSetIter N (objSetInstsL (ser O) l acc.reverse) D) F₁ := by
      rw [← hRS, ← hF₁]; exact hout₁
    have hlo₁' : F + T + 1 ≤ F₁ := by rw [← hF₁]; exact hlo₁
    have hhi₁' : F₁ ≤ F + T + 1 + sf.time l acc.reverse D := by rw [← hF₁]; exact hhi₁
    have y₁beta : y₁.regs coBeta = x.regs coBeta := by
      rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp [x₂beta]
    have y₁half : y₁.regs coHalf = x.regs coHalf := by
      rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp [x₂half]
    have y₁env : y₁.regs coEnv = x.regs coEnv := by
      rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp [x₂env]
    wram_exec [hRS, hF₁]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [hmem₁ c (by omega), em₁, x₂low c hc],
      by wram_simp [y₁env], by wram_simp [y₁beta], by wram_simp [y₁half]⟩
    wram_simp
    exact hout₁'

end ObjFinW

end ShortestVectorLIP.WordRAM.SW19W
