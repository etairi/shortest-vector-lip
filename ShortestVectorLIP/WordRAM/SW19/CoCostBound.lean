import ShortestVectorLIP.WordRAM.SW19.CoCode
import ShortestVectorLIP.Algorithm.SW19.SizesSteps

/-!
# [SW19, Theorem 17] on the word RAM: the time certificate from per-procedure bounds (M9, W7)

The program `Sw19CodeW.program` of `WordRAM/SW19/CoCode.lean` runs the generic driver on the
transition code `Disp.code F` of the six procedures with the fuel `2^w - 1`; its time
`codeTime F w X ρ S` is the driver's time with the gas `2 · execNodes`, plus a constant. This file
reduces the time certificate `Sw19CodeW.Sw19Cert F` of stage W7 to two facts per procedure:

* `CostCallsOK O i c Nb`: the coroutine issues exactly the requests `sw19Calls O f r` of F8;
* `CostProcOK O Nb T`: one bound `costShape A e N s = A · 2^{e N} · (s + 1)^e` on the start time of
  every request `r` of the procedure with `SizeOK N s r`, and on the resume time of every suspended
  state of such a request, for answers satisfying F8's generator bound `GensOK` whose requests
  are F8's exact requests and satisfy `SizeOK N s` (all hold along the executed call tree,
  `sizeOK_of_execCall_top`, `sizeOK_of_mem_sw19Calls_fuelRec`, `gensOK_fuelRec`).

The node count at the fuel `2^w - 1` comes from `execNodes_eq_sw19Nodes`, `sw19Nodes_le` (any fuel
above the potential) and `potObj_le_citedExpPolyBound`; the uniform bound on the executed transitions
from the per-procedure bounds; the driver's time from `GMachineDriver.time_init_nodes_le_of_exec`.
All bounds are in the degree `N` and the size `s = N + hfObjSize X + |S|` (bit lengths do not enter:
the permutation entries are single words). It proves no numbered statement of [SW19] or of the
paper.

## Main results

* `costShape` and its algebra (`costShape_add_le`, `costShape_mul_le`, `costShape_poly`,
  `costShape_le_citedExpPolyBound`, …).
* `CostProcOK`, `CostCallsOK`; `cost_callsOf_sw19Co` (the calls hypothesis of the one coroutine).
* `cost_codeTime_le`: `codeTime F w X ρ S ≤ 2 · citedExpPolyBound 84 N s · (B + 58) + 90` for a
  uniform bound `B = costShape A e N s` of the procedures.
* **`cost_exists_cert`, `costCert`**: the certificate `Sw19CodeW.Sw19Cert F` from the six calls
  facts and the six cost facts.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

/-! ### The cost shape -/

/-- **The cost shape** `c · 2^{d N} · (s + 1)^d`: single exponential in the degree `N`, polynomial
in the size `s`. -/
def costShape (c d N s : ℕ) : ℕ := c * (2 ^ (d * N) * (s + 1) ^ d)

section Shape

variable {N s x y c c' d d' : ℕ}

theorem costShape_unit_pos (d N s : ℕ) : 0 < 2 ^ (d * N) * (s + 1) ^ d := by positivity

/-- The cost shape is monotone in its constants. -/
theorem costShape_mono (hc : c ≤ c') (hd : d ≤ d') (N s : ℕ) :
    costShape c d N s ≤ costShape c' d' N s := by
  unfold costShape
  have h1 : 2 ^ (d * N) ≤ 2 ^ (d' * N) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right N hd)
  have h2 : (s + 1) ^ d ≤ (s + 1) ^ d' := Nat.pow_le_pow_right (Nat.succ_pos s) hd
  exact Nat.mul_le_mul hc (Nat.mul_le_mul h1 h2)

/-- A bound by a cost shape is monotone in the constants. -/
theorem costShape_le_of_le (h : x ≤ costShape c d N s) (hc : c ≤ c') (hd : d ≤ d') :
    x ≤ costShape c' d' N s :=
  h.trans (costShape_mono hc hd N s)

theorem costShape_add_eq (c c' d N s : ℕ) :
    costShape c d N s + costShape c' d N s = costShape (c + c') d N s := by
  unfold costShape
  ring

/-- **Sums**: constants add, exponents take the maximum. -/
theorem costShape_add_le (h1 : x ≤ costShape c d N s) (h2 : y ≤ costShape c' d' N s) :
    x + y ≤ costShape (c + c') (max d d') N s := by
  rw [← costShape_add_eq]
  exact Nat.add_le_add (costShape_le_of_le h1 le_rfl (le_max_left _ _))
    (costShape_le_of_le h2 le_rfl (le_max_right _ _))

theorem costShape_mul_eq (c c' d d' N s : ℕ) :
    costShape c d N s * costShape c' d' N s = costShape (c * c') (d + d') N s := by
  unfold costShape
  rw [Nat.add_mul, pow_add, pow_add]
  ring

/-- **Products**: constants and exponents multiply and add. -/
theorem costShape_mul_le (h1 : x ≤ costShape c d N s) (h2 : y ≤ costShape c' d' N s) :
    x * y ≤ costShape (c * c') (d + d') N s := by
  rw [← costShape_mul_eq]
  exact Nat.mul_le_mul h1 h2

theorem costShape_pow_eq (c d e N s : ℕ) :
    costShape c d N s ^ e = costShape (c ^ e) (d * e) N s := by
  unfold costShape
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show d * N * e = d * e * N by ring]

theorem costShape_const_mul (A c d N s : ℕ) : A * costShape c d N s = costShape (A * c) d N s := by
  unfold costShape
  ring

theorem costShape_succ_le (h : x ≤ costShape c d N s) : x + 1 ≤ costShape (c + 1) d N s := by
  have hu := costShape_unit_pos d N s
  unfold costShape at h ⊢
  rw [Nat.succ_mul]
  omega

/-- **Polynomials of shaped quantities**: `A (x + 1)^e` is shaped if `x` is. -/
theorem costShape_poly (A e : ℕ) (h : x ≤ costShape c d N s) :
    A * (x + 1) ^ e ≤ costShape (A * (c + 1) ^ e) (d * e) N s := by
  calc A * (x + 1) ^ e ≤ A * costShape (c + 1) d N s ^ e :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left (costShape_succ_le h) e)
    _ = costShape (A * (c + 1) ^ e) (d * e) N s := by
        rw [costShape_pow_eq, costShape_const_mul]

/-- Constants are shaped. -/
theorem le_costShape_const (c N s : ℕ) : c ≤ costShape c 0 N s := by
  simp [costShape]

/-- The size is shaped. -/
theorem le_costShape_size (h : x ≤ s) : x ≤ costShape 1 1 N s := by
  unfold costShape
  rw [Nat.one_mul, pow_one, Nat.one_mul]
  exact h.trans ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))

/-- Powers of two in the degree are shaped. -/
theorem le_costShape_two_pow (h : x ≤ 2 ^ (d * N)) : x ≤ costShape 1 d N s := by
  unfold costShape
  rw [Nat.one_mul]
  exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- **The generator bound** `sizeGens N s ≤ 5 · 2^{2N} (s + 1)²` for `N ≤ s`. -/
theorem sizeGens_le_costShape (hN : N ≤ s) : sizeGens N s ≤ costShape 5 2 N s := by
  unfold sizeGens costShape
  have h1 : (N + N) * (N + N) ≤ 4 * (s * s) := by nlinarith
  have h2 : s + 4 * (s * s) ≤ 5 * (s + 1) ^ 2 := by nlinarith
  have h3 : (s + 1) ^ 2 ≤ 2 ^ (2 * N) * (s + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- `citedExpPolyBound` is a cost shape. -/
theorem citedExpPolyBound_eq_costShape (c N s : ℕ) :
    citedExpPolyBound c N s = costShape (c ^ c) c N s := by
  unfold citedExpPolyBound costShape
  rw [mul_pow]
  ring

/-- **A cost shape below the cited bound**: `costShape c d ≤ citedExpPolyBound c'` for
`c, d ≤ c'`, `1 ≤ c'`. -/
theorem costShape_le_citedExpPolyBound (hc : c ≤ c') (hd : d ≤ c') (h1 : 1 ≤ c') :
    costShape c d N s ≤ citedExpPolyBound c' N s := by
  rw [citedExpPolyBound_eq_costShape]
  exact costShape_mono (hc.trans (Nat.le_self_pow (by omega) c')) hd N s

end Shape

/-! ### The facts of one procedure -/

section Proc

/-- **The start bound of a procedure** `i` with transitions `T`: every request `r` of rank `i` with
`SizeOK N s r` (and `N ≤ s`) starts within `costShape A e N s` instructions, at every width. -/
def CostStartOK {i : ℕ} {c : GStepCo Req Req Ans} (T : ProcTrans i c) (A e : ℕ) : Prop :=
  ∀ (w N s : ℕ) (r : Req), r.rank = i → N ≤ s → SizeOK N s r → T.startTime w r ≤ costShape A e N s

/-- **The resume bound of a procedure** `i` with transitions `T` and request bound `Nb`: for every
request `r` of rank `i` with `SizeOK N s r` (and `N ≤ s`) and answers `f` satisfying the generator
bound `GensOK` everywhere, whose requests (in the run of `r`) are the exact requests
`sw19Calls O f r` and satisfy `SizeOK N s`, every suspended
state `st` waiting for `r'` resumes with `f r'` within `costShape A e N s` instructions. -/
def CostResumeOK (O : MembershipOracle) {i : ℕ} {c : GStepCo Req Req Ans} (Nb : Req → ℕ)
    (T : ProcTrans i c) (A e : ℕ) : Prop :=
  ∀ (w N s : ℕ) (f : Req → Ans) (r r' : Req) (st : c.σ), r.rank = i → N ≤ s → SizeOK N s r →
    (∀ t, GensOK f t) → GYield.calls c.resume f (Nb r) (c.start r) = sw19Calls O f r →
    (∀ t ∈ GYield.calls c.resume f (Nb r) (c.start r), SizeOK N s t) →
    (r', st) ∈ GYield.suspensions c.resume f (Nb r) (c.start r) →
    T.resumeTime w st (f r') ≤ costShape A e N s

/-- **The cost facts of a procedure** needed by the global bound: one cost shape for its start and
resume transitions. -/
def CostProcOK (O : MembershipOracle) {i : ℕ} {c : GStepCo Req Req Ans} (Nb : Req → ℕ)
    (T : ProcTrans i c) : Prop :=
  ∃ A e, CostStartOK T A e ∧ CostResumeOK O Nb T A e

/-- **The calls of a procedure** are the exact requests `sw19Calls` of F8. -/
def CostCallsOK (O : MembershipOracle) (i : ℕ) (c : GStepCo Req Req Ans) (Nb : Req → ℕ) :
    Prop :=
  ∀ (f : Req → Ans) (r : Req), r.rank = i →
    GYield.calls c.resume f (Nb r) (c.start r) = sw19Calls O f r

variable {i : ℕ} {c : GStepCo Req Req Ans} {Nb : Req → ℕ} {T : ProcTrans i c}

theorem CostStartOK.mono {A e A' e' : ℕ} (h : CostStartOK T A e) (hA : A ≤ A') (he : e ≤ e') :
    CostStartOK T A' e' :=
  fun w N s r hr hN hs => costShape_le_of_le (h w N s r hr hN hs) hA he

theorem CostResumeOK.mono {O : MembershipOracle} {A e A' e' : ℕ} (h : CostResumeOK O Nb T A e)
    (hA : A ≤ A') (he : e ≤ e') : CostResumeOK O Nb T A' e' :=
  fun w N s f r r' st hr hN hs hg he' hc hp =>
    costShape_le_of_le (h w N s f r r' st hr hN hs hg he' hc hp) hA he

/-- **Assembling the cost facts** from separate start and resume bounds. -/
theorem CostProcOK.of {O : MembershipOracle} (hs : ∃ A e, CostStartOK T A e)
    (hr : ∃ A e, CostResumeOK O Nb T A e) : CostProcOK O Nb T := by
  obtain ⟨A₁, e₁, h₁⟩ := hs
  obtain ⟨A₂, e₂, h₂⟩ := hr
  exact ⟨A₁ + A₂, max e₁ e₂, h₁.mono (by omega) (le_max_left _ _),
    h₂.mono (by omega) (le_max_right _ _)⟩

/-- A procedure without states has nothing to resume. -/
theorem costResumeOK_of_isEmpty {O : MembershipOracle} [IsEmpty c.σ] (A e : ℕ) :
    CostResumeOK O Nb T A e :=
  fun _ _ _ _ _ _ st => isEmptyElim st

end Proc

/-! ### The six procedures -/

section Family

variable {O : MembershipOracle} {P₀ : ProcCo O 0} {P₁ : ProcCo O 1} {P₂ : ProcCo O 2}
  {P₃ : ProcCo O 3} {P₄ : ProcCo O 4} {P₅ : ProcCo O 5}

/-- **The calls hypothesis of the one coroutine** (for `execNodes_eq_sw19Nodes`,
`sizeOK_of_execCall_top`), from the calls facts of the six procedures. -/
theorem cost_callsOf_sw19Co (h0 : CostCallsOK O 0 P₀.co P₀.bound)
    (h1 : CostCallsOK O 1 P₁.co P₁.bound) (h2 : CostCallsOK O 2 P₂.co P₂.bound)
    (h3 : CostCallsOK O 3 P₃.co P₃.bound) (h4 : CostCallsOK O 4 P₄.co P₄.bound)
    (h5 : CostCallsOK O 5 P₅.co P₅.bound) (f : Req → Ans) (r : Req) :
    (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).callsOf f (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) r = sw19Calls O f r := by
  refine (callsOf_sumCo (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co)
    (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound) f r).trans ?_
  have hr := rank_le_five r
  generalize hi : r.rank = i at hr ⊢
  match i, hi, hr with
  | 0, hi, _ => exact h0 f r hi
  | 1, hi, _ => exact h1 f r hi
  | 2, hi, _ => exact h2 f r hi
  | 3, hi, _ => exact h3 f r hi
  | 4, hi, _ => exact h4 f r hi
  | 5, hi, _ => exact h5 f r hi
  | _ + 6, _, hr => omega

/-- **One cost shape for the six procedures**, indexed by rank (`F.trans`). -/
theorem cost_family (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (h0 : CostProcOK O P₀.bound F.t0)
    (h1 : CostProcOK O P₁.bound F.t1) (h2 : CostProcOK O P₂.bound F.t2)
    (h3 : CostProcOK O P₃.bound F.t3) (h4 : CostProcOK O P₄.bound F.t4)
    (h5 : CostProcOK O P₅.bound F.t5) :
    ∃ A e, (∀ (w N s : ℕ) (r : Req), N ≤ s → SizeOK N s r →
        (F.trans r.rank).startTime w r ≤ costShape A e N s) ∧
      ∀ (w N s : ℕ) (f : Req → Ans) (r r' : Req)
        (st : (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).σ), N ≤ s → SizeOK N s r →
        (∀ t, GensOK f t) →
        GYield.calls (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).resume f
          (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r)
          ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).start r) = sw19Calls O f r →
        (∀ t ∈ GYield.calls (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).resume f
          (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r)
          ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).start r), SizeOK N s t) →
        (r', st) ∈ GYield.suspensions (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).resume
          f (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r)
          ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).start r) →
        (F.trans r.rank).resumeTime w st (f r') ≤ costShape A e N s := by
  obtain ⟨A0, e0, s0, r0⟩ := h0
  obtain ⟨A1, e1, s1, r1⟩ := h1
  obtain ⟨A2, e2, s2, r2⟩ := h2
  obtain ⟨A3, e3, s3, r3⟩ := h3
  obtain ⟨A4, e4, s4, r4⟩ := h4
  obtain ⟨A5, e5, s5, r5⟩ := h5
  refine ⟨A0 + A1 + A2 + A3 + A4 + A5, max e0 (max e1 (max e2 (max e3 (max e4 e5)))), ?_, ?_⟩
  · intro w N s r hN hs
    have hr := rank_le_five r
    generalize hi : r.rank = i at hr ⊢
    match i, hi, hr with
    | 0, hi, _ => exact costShape_le_of_le (s0 w N s r hi hN hs) (by omega) (by omega)
    | 1, hi, _ => exact costShape_le_of_le (s1 w N s r hi hN hs) (by omega) (by omega)
    | 2, hi, _ => exact costShape_le_of_le (s2 w N s r hi hN hs) (by omega) (by omega)
    | 3, hi, _ => exact costShape_le_of_le (s3 w N s r hi hN hs) (by omega) (by omega)
    | 4, hi, _ => exact costShape_le_of_le (s4 w N s r hi hN hs) (by omega) (by omega)
    | 5, hi, _ => exact costShape_le_of_le (s5 w N s r hi hN hs) (by omega) (by omega)
    | _ + 6, _, hr => omega
  · intro w N s f r
    have hr := rank_le_five r
    generalize hi : r.rank = i at hr ⊢
    match i, hi, hr with
    | 0, hi, _ => exact fun r' st hN hs hg he hc hp =>
        costShape_le_of_le (r0 w N s f r r' st hi hN hs hg he hc hp) (by omega) (by omega)
    | 1, hi, _ => exact fun r' st hN hs hg he hc hp =>
        costShape_le_of_le (r1 w N s f r r' st hi hN hs hg he hc hp) (by omega) (by omega)
    | 2, hi, _ => exact fun r' st hN hs hg he hc hp =>
        costShape_le_of_le (r2 w N s f r r' st hi hN hs hg he hc hp) (by omega) (by omega)
    | 3, hi, _ => exact fun r' st hN hs hg he hc hp =>
        costShape_le_of_le (r3 w N s f r r' st hi hN hs hg he hc hp) (by omega) (by omega)
    | 4, hi, _ => exact fun r' st hN hs hg he hc hp =>
        costShape_le_of_le (r4 w N s f r r' st hi hN hs hg he hc hp) (by omega) (by omega)
    | 5, hi, _ => exact fun r' st hN hs hg he hc hp =>
        costShape_le_of_le (r5 w N s f r r' st hi hN hs hg he hc hp) (by omega) (by omega)
    | _ + 6, _, hr => omega

end Family

/-! ### The time of the program -/

section Time

variable {O : MembershipOracle} {P₀ : ProcCo O 0} {P₁ : ProcCo O 1} {P₂ : ProcCo O 2}
  {P₃ : ProcCo O 3} {P₄ : ProcCo O 4} {P₅ : ProcCo O 5}

/-- **The time of the program** for a uniform cost shape of the procedures: at most
`2 · citedExpPolyBound 84 N s · (costShape A e N s + 58) + 90` for `s = N + hfObjSize X + |S|`,
whenever the fuel is below `2^w`. -/
theorem cost_codeTime_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅)
    (hcalls : ∀ (f : Req → Ans) (r : Req),
      (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).callsOf f (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) r = sw19Calls O f r)
    {A e : ℕ}
    (hstart : ∀ (w N s : ℕ) (r : Req), N ≤ s → SizeOK N s r →
      (F.trans r.rank).startTime w r ≤ costShape A e N s)
    (hresume : ∀ (w N s : ℕ) (f : Req → Ans) (r r' : Req)
        (st : (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).σ), N ≤ s → SizeOK N s r →
        (∀ t, GensOK f t) →
        GYield.calls (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).resume f
          (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r)
          ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).start r) = sw19Calls O f r →
        (∀ t ∈ GYield.calls (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).resume f
          (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r)
          ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).start r), SizeOK N s t) →
        (r', st) ∈ GYield.suspensions (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).resume
          f (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r)
          ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r.rank).start r) →
        (F.trans r.rank).resumeTime w st (f r') ≤ costShape A e N s)
    (w : ℕ) {N : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N)))
    (hfuel : sw19Fuel N X < 2 ^ w) :
    Sw19CodeW.codeTime F w X ρ S ≤
      2 * citedExpPolyBound 84 N (N + hfObjSize X + S.length) *
        (costShape A e N (N + hfObjSize X + S.length) + 58) + 90 := by
  have hN : N ≤ N + hfObjSize X + S.length := by omega
  have hc' : ∀ (f : Req → Ans) (r t : Req),
      t ∈ (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).callsOf f (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) r →
        t ∈ sw19Calls O f r := fun f r t ht => by rwa [hcalls f r] at ht
  have hT := GMachineDriver.time_init_nodes_le_of_exec (Disp.code F) sw19Ans₀
    (sw19Co_computes P₀ P₁ P₂ P₃ P₄ P₅) w (k := 2 ^ w - 1) (r := .obj N X (ρ, S))
    (B := costShape A e N (N + hfObjSize X + S.length) + Disp.dispκ) ?hs ?hr
  case hs =>
    rintro r' ⟨k', hk'⟩
    have hsz := sizeOK_of_execCall_top O hc' hk'
    rw [Disp.code_startTime]
    exact Nat.add_le_add_right (hstart w N _ r' hN hsz) _
  case hr =>
    rintro r'' st a ⟨k', r₀, hcall, hsusp, rfl⟩
    have hsz := sizeOK_of_execCall_top O hc' hcall
    have hsusp' : (r'', st) ∈ (GYield.suspensions
        (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r₀.rank).resume
        (GMachine.fuelRec sw19Ans₀ (sw19Step O) k')
        (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r₀.rank r₀)
        ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r₀.rank).start r₀)).map
          (fun p => (p.1, (⟨r₀.rank, p.2⟩ : (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).σ))) := by
      rw [← suspensions_sumCo]
      exact hsusp
    obtain ⟨⟨q, st'⟩, hq, he⟩ := List.mem_map.1 hsusp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Disp.code_resumeTime]
    have hceq : GYield.calls (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r₀.rank).resume
        (GMachine.fuelRec sw19Ans₀ (sw19Step O) k')
        (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r₀.rank r₀)
        ((procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co r₀.rank).start r₀) =
          sw19Calls O (GMachine.fuelRec sw19Ans₀ (sw19Step O) k') r₀ :=
      (callsOf_sumCo (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co)
        (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound) _ r₀).symm.trans
        (hcalls _ r₀)
    refine Nat.add_le_add_right
      (hresume w N _ _ r₀ q st' hN hsz (gensOK_fuelRec O k') hceq (fun t ht => ?_) hq) _
    rw [hceq] at ht
    exact sizeOK_of_mem_sw19Calls_fuelRec O hsz ht
  have hn : GMachine.execNodes (sw19Co P₀ P₁ P₂ P₃ P₄ P₅) sw19Ans₀
      (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) (sw19Step O) (2 ^ w - 1) (.obj N X (ρ, S)) ≤
        citedExpPolyBound 84 N (N + hfObjSize X + S.length) := by
    rw [execNodes_eq_sw19Nodes O hcalls]
    refine (sw19Nodes_le O (2 ^ w - 1) (.obj N X (ρ, S)) trivial ?_).trans (potObj_le_citedExpPolyBound X S)
    show potObj N X < 2 ^ w - 1
    unfold sw19Fuel at hfuel
    omega
  unfold Sw19CodeW.codeTime Sw19CodeW.sw19Codeκ
  have hκ : Disp.dispκ = 24 := rfl
  rw [hκ] at hT
  have hm : 2 * GMachine.execNodes (sw19Co P₀ P₁ P₂ P₃ P₄ P₅) sw19Ans₀
      (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) (sw19Step O) (2 ^ w - 1) (.obj N X (ρ, S)) *
        (costShape A e N (N + hfObjSize X + S.length) + 24 + 34) ≤
      2 * citedExpPolyBound 84 N (N + hfObjSize X + S.length) *
        (costShape A e N (N + hfObjSize X + S.length) + 58) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) le_rfl
  omega

/-- **The certificate in existential form**: a constant `c ≥ 2` bounding the fuel and the time of
the program by `citedExpPolyBound c N (N + hfObjSize X + |S|)`, from the six calls facts and the
six cost facts. -/
theorem cost_exists_cert (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅)
    (c0 : CostCallsOK O 0 P₀.co P₀.bound) (c1 : CostCallsOK O 1 P₁.co P₁.bound)
    (c2 : CostCallsOK O 2 P₂.co P₂.bound) (c3 : CostCallsOK O 3 P₃.co P₃.bound)
    (c4 : CostCallsOK O 4 P₄.co P₄.bound) (c5 : CostCallsOK O 5 P₅.co P₅.bound)
    (h0 : CostProcOK O P₀.bound F.t0) (h1 : CostProcOK O P₁.bound F.t1)
    (h2 : CostProcOK O P₂.bound F.t2) (h3 : CostProcOK O P₃.bound F.t3)
    (h4 : CostProcOK O P₄.bound F.t4) (h5 : CostProcOK O P₅.bound F.t5) :
    ∃ c, 2 ≤ c ∧
      (∀ {N : ℕ} (X : HFObj N) (S : List (Equiv.Perm (Fin N))),
        sw19Fuel N X ≤ citedExpPolyBound c N (N + hfObjSize X + S.length)) ∧
      ∀ (w : ℕ) {N : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))),
        2 ≤ w → sw19Fuel N X < 2 ^ w →
        Sw19CodeW.codeTime F w X ρ S ≤ citedExpPolyBound c N (N + hfObjSize X + S.length) := by
  obtain ⟨A, e, hs, hr⟩ := cost_family F h0 h1 h2 h3 h4 h5
  have hcalls := cost_callsOf_sw19Co c0 c1 c2 c3 c4 c5
  refine ⟨2 * 84 ^ 84 * (A + 58) + 90 + 84 + e, by omega, fun {N} X S => ?_,
    fun w {N} X ρ S _ hfuel => ?_⟩
  · -- the fuel: `potObj + 1 ≤ citedExpPolyBound 84 + 1`
    have h := potObj_le_citedExpPolyBound X S
    rw [citedExpPolyBound_eq_costShape] at h
    have h' : sw19Fuel N X ≤ costShape (84 ^ 84 + 1) 84 N (N + hfObjSize X + S.length) :=
      costShape_succ_le h
    exact h'.trans (costShape_le_citedExpPolyBound (by omega) (by omega) (by omega))
  · refine (cost_codeTime_le F hcalls hs hr w X ρ S hfuel).trans ?_
    set s := N + hfObjSize X + S.length
    have hB : costShape A e N s + 58 ≤ costShape (A + 58) e N s :=
      costShape_le_of_le (costShape_add_le le_rfl (le_costShape_const 58 N s)) le_rfl
        (by omega)
    have hE : citedExpPolyBound 84 N s ≤ costShape (84 ^ 84) 84 N s :=
      (citedExpPolyBound_eq_costShape 84 N s).le
    have hP : 2 * citedExpPolyBound 84 N s * (costShape A e N s + 58) ≤
        costShape (2 * (84 ^ 84 * (A + 58))) (0 + (84 + e)) N s := by
      rw [Nat.mul_assoc]
      exact costShape_mul_le (le_costShape_const 2 N s) (costShape_mul_le hE hB)
    have hQ : 2 * citedExpPolyBound 84 N s * (costShape A e N s + 58) + 90 ≤
        costShape (2 * (84 ^ 84 * (A + 58)) + 90) (max (0 + (84 + e)) 0) N s :=
      costShape_add_le hP (le_costShape_const 90 N s)
    refine hQ.trans (costShape_le_citedExpPolyBound ?_ ?_ (by omega))
    · have : 2 * (84 ^ 84 * (A + 58)) = 2 * 84 ^ 84 * (A + 58) := by ring
      omega
    · omega

/-- **The time certificate of stage W7** (`Sw19CodeW.Sw19Cert F`) for the transitions `F`, from the
calls facts and the cost facts of the six procedures. -/
noncomputable def costCert (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅)
    (c0 : CostCallsOK O 0 P₀.co P₀.bound) (c1 : CostCallsOK O 1 P₁.co P₁.bound)
    (c2 : CostCallsOK O 2 P₂.co P₂.bound) (c3 : CostCallsOK O 3 P₃.co P₃.bound)
    (c4 : CostCallsOK O 4 P₄.co P₄.bound) (c5 : CostCallsOK O 5 P₅.co P₅.bound)
    (h0 : CostProcOK O P₀.bound F.t0) (h1 : CostProcOK O P₁.bound F.t1)
    (h2 : CostProcOK O P₂.bound F.t2) (h3 : CostProcOK O P₃.bound F.t3)
    (h4 : CostProcOK O P₄.bound F.t4) (h5 : CostProcOK O P₅.bound F.t5) :
    Sw19CodeW.Sw19Cert F where
  c := Classical.choose (cost_exists_cert F c0 c1 c2 c3 c4 c5 h0 h1 h2 h3 h4 h5)
  two_le := (Classical.choose_spec (cost_exists_cert F c0 c1 c2 c3 c4 c5 h0 h1 h2 h3 h4 h5)).1
  fuel_le := fun X S =>
    (Classical.choose_spec (cost_exists_cert F c0 c1 c2 c3 c4 c5 h0 h1 h2 h3 h4 h5)).2.1 X S
  time_le := fun w {_} X ρ S hw hfuel =>
    (Classical.choose_spec (cost_exists_cert F c0 c1 c2 c3 c4 c5 h0 h1 h2 h3 h4 h5)).2.2 w X ρ S
      hw hfuel

end Time

end ShortestVectorLIP.WordRAM.SW19W
