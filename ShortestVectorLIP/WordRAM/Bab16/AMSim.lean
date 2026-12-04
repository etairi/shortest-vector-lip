import ShortestVectorLIP.WordRAM.Bab16.AMCompile

/-!
# [Bab16], route A: the abstract machine simulates the cost language

The simulation theorem (S1) of stage 1 (`docs/notes/Bab16-routeA-probe.md`, §6.4): a run of a
well-formed procedure `P` over the empty signature on an entry `E` (`GraphIso.Cost.Runs`) is
matched by a run of the abstract machine on the compiled program `amCode P E`, from the entry to
the final `halt`, with the same result, and with total weight at most
`csize 1 (E Lv 0) + amK P E * Trace.localCost tr` (`amCode_sim`). No numbered lemma of the paper
corresponds to this file; it serves the removal of the cited algorithm [Bab16].

The proof follows upstream's `comp_sat` (`GraphIso/TM/Compile.lean`) without the Turing-machine
encoding. The value side `Ty.denote` and the level side `Lv` of a program are related by the
relational well-formedness `Prog.Wf`; `EnvOK Γ d env` says that the environment, of length `d`,
holds at index `ix d k` the value of every variable pair `⟨t, x, k⟩ ∈ Γ`.

* `SimP O P tbl K fuel`: every evaluation within `fuel` of a program whose code is placed in
  `tbl` is matched by a run from its first label to its continuation, with the environment and
  the stack restored and the value in the accumulator, of weight at most
  `csize d p + K * localCost tr`.
* `SimL O P tbl K fuel`: the same for a loop resumed at its test label with any state.
* Both hold for every fuel (`sim_all`), by induction on the fuel; folds need an inner induction on
  the remaining list (`fold_loop`). A charged unit (a loop or fold iteration, a recursive call)
  pays for the at most `K` uncharged instructions around it: `K` exceeds the code size of every
  loop body, fold body and of the procedure body.
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open GraphIso.Cost

/-! ### Environments -/

/-- The environment `env` represents the context `Γ` in a frame of depth `d`. -/
def EnvOK (Γ : WfCtx Ty.denote Lv) (d : ℕ) (env : List AMVal) : Prop :=
  env.length = d ∧ ∀ e ∈ Γ, e.2.2 < d ∧ env[ix d e.2.2]? = some ⟨e.1, e.2.1⟩

namespace EnvOK

variable {Γ Γ' : WfCtx Ty.denote Lv} {d : ℕ} {env : List AMVal}

theorem var (h : EnvOK Γ d env) {t : Ty} {x₁ : t.denote} {x₂ : ℕ} (hx : ⟨t, x₁, x₂⟩ ∈ Γ) :
    env[ix d x₂]? = some ⟨t, x₁⟩ :=
  (h.2 _ hx).2

theorem sub (h : EnvOK Γ d env) (hs : Γ' ⊆ Γ) : EnvOK Γ' d env :=
  ⟨h.1, fun e he => h.2 e (hs he)⟩

/-- An extra entry on top of the environment. -/
theorem cons (h : EnvOK Γ d env) (u : AMVal) : EnvOK Γ (d + 1) (u :: env) := by
  refine ⟨by simp [h.1], fun e he => ?_⟩
  obtain ⟨hlt, hget⟩ := h.2 e he
  refine ⟨Nat.lt_succ_of_lt hlt, ?_⟩
  have hix : ∀ k : ℕ, k < d → ix (d + 1) k = ix d k + 1 := fun k hk => by unfold ix; omega
  rw [hix _ hlt, List.getElem?_cons_succ]
  exact hget

/-- A new variable at level `d`, on top of the environment. -/
theorem push (h : EnvOK Γ d env) {t : Ty} (v : t.denote) :
    EnvOK (⟨t, v, d⟩ :: Γ) (d + 1) (⟨t, v⟩ :: env) := by
  have hc := h.cons ⟨t, v⟩
  refine ⟨hc.1, fun e he => ?_⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨by simp, by simp [ix]⟩
  · exact hc.2 e he

/-- The environment of a procedure body: its argument at level `0`. -/
theorem single {t : Ty} (v : t.denote) : EnvOK [⟨t, v, 0⟩] 1 [⟨t, v⟩] := by
  refine ⟨rfl, fun e he => ?_⟩
  rw [List.mem_singleton] at he
  subst he
  exact ⟨by simp, by simp [ix]⟩

end EnvOK

/-- Arguments related by `Args.Wf` are read from a represented environment. -/
theorem argsAt_of_wf {Γ : WfCtx Ty.denote Lv} {d : ℕ} {env : List AMVal} (hE : EnvOK Γ d env)
    {ts : List Ty} {xs₁ : Args Ty.denote ts} {xs₂ : Args Lv ts} (h : Args.Wf Γ xs₁ xs₂) :
    ArgsAt env (argIdx d xs₂) xs₁ := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hE.var hx) ih

theorem le_one_add_mul {c K : ℕ} (hK : 1 ≤ K) : c ≤ 1 + K * c := by
  have := Nat.mul_le_mul_right c hK
  omega

theorem localCost_single (k : LocalKind) (u : ℕ) :
    Trace.localCost ([Event.local k u] : Trace Signature.empty) = u := by
  simp

/-! ### The simulation statements -/

section Sim

variable {a b : Ty} (O : Oracle Signature.empty) (P : Proc Signature.empty a b)
  (tbl : ℕ → Instr) (K : ℕ)

/-- **The simulation at a given fuel**: an evaluation of `p₁` within `fuel`, related to `p₂` by
`Prog.Wf`, is matched by a run of the code of `p₂` from its first label `L` to its continuation
`κ`, with the value in the accumulator, of weight at most `csize d p₂ + K * localCost tr`. -/
def SimP (fuel : ℕ) : Prop :=
  ∀ {t : Ty} {Γ : WfCtx Ty.denote Lv} {p₁ : Prog Signature.empty (a, b) Ty.denote t}
    {p₂ : Prog Signature.empty (a, b) Lv t}, Prog.Wf true Γ p₁ p₂ →
    ∀ {v : t.denote} {tr : Trace Signature.empty},
      eval O (P Ty.denote) fuel p₁ = some (v, tr) →
      ∀ {L d κ : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)},
        Placed tbl L (emit L d p₂ κ) → EnvOK Γ d env → csize d p₂ ≤ K →
        ∃ W, Steps tbl ⟨L, env, acc, stk⟩ ⟨κ, env, ⟨t, v⟩, stk⟩ W ∧
          W ≤ csize d p₂ + K * Trace.localCost tr

/-- **The simulation of a resumed loop**: an evaluation of `loop x f₁` within `fuel` is matched
by a run from the loop's test label `L + 1`, with the state `x` in the accumulator, of weight at
most `K * localCost tr`. -/
def SimL (fuel : ℕ) : Prop :=
  ∀ {s : Ty} {Γ : WfCtx Ty.denote Lv}
    {f₁ : s.denote → Prog Signature.empty (a, b) Ty.denote (.option s)}
    {f₂ : ℕ → Prog Signature.empty (a, b) Lv (.option s)},
    (∀ v₁ v₂, Prog.Wf true (⟨s, v₁, v₂⟩ :: Γ) (f₁ v₁) (f₂ v₂)) →
    ∀ {x v : s.denote} {tr : Trace Signature.empty},
      eval O (P Ty.denote) fuel (.loop x f₁) = some (v, tr) →
      ∀ {L d κ x₂ : ℕ} {env : List AMVal} {stk : List (ℕ × List AMVal)},
        Placed tbl L (emit L d (.loop x₂ f₂) κ) → EnvOK Γ d env →
        csize d (.loop x₂ f₂) ≤ K →
        ∃ W, Steps tbl ⟨L + 1, env, ⟨s, x⟩, stk⟩ ⟨κ, env, ⟨s, v⟩, stk⟩ W ∧
          W ≤ K * Trace.localCost tr

/-- The loop of a fold, from its test label `T` with the remaining list on top of the
environment and the accumulator `u`. -/
theorem fold_loop {fuel : ℕ} (ihP : SimP O P tbl K fuel) {a' b' : Ty} {Γ : WfCtx Ty.denote Lv}
    {f₁ : b'.denote → a'.denote → Prog Signature.empty (a, b) Ty.denote b'}
    {f₂ : ℕ → ℕ → Prog Signature.empty (a, b) Lv b'}
    (hf : ∀ acc₁ acc₂ x₁ x₂,
      Prog.Wf true (⟨b', acc₁, acc₂⟩ :: ⟨a', x₁, x₂⟩ :: Γ) (f₁ acc₁ x₁) (f₂ acc₂ x₂))
    {d T B E κ : ℕ} (hT : tbl T = .foldStep B κ)
    (hB : Placed tbl B (emit B (d + 3) (f₂ (d + 1) (d + 2)) E)) (hP : tbl E = .pop 2 T)
    (hK : csize (d + 3) (f₂ (d + 1) (d + 2)) + 2 ≤ K) {env : List AMVal} (hE : EnvOK Γ d env)
    {stk : List (ℕ × List AMVal)} :
    ∀ (l : List a'.denote) (u v : b'.denote) (tr : Trace Signature.empty),
      foldRun (fun acc x => eval O (P Ty.denote) fuel (f₁ acc x)) l u = some (v, tr) →
      ∃ W, Steps tbl ⟨T, ⟨.list a', l⟩ :: env, ⟨b', u⟩, stk⟩ ⟨κ, env, ⟨b', v⟩, stk⟩ W ∧
        W ≤ 1 + K * Trace.localCost tr := by
  intro l
  induction l with
  | nil =>
    intro u v tr h
    simp only [foldRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, .single (.foldNil hT), by simp⟩
  | cons x xs ih =>
    intro u v tr h
    obtain ⟨t₀, h₁, rfl⟩ := consT_eq_some.1 h
    obtain ⟨u', t₁, t₂, h₂, h₃, rfl⟩ := seqT_eq_some.1 h₁
    have hE₃ : EnvOK (⟨b', u, d + 1⟩ :: ⟨a', x, d + 2⟩ :: Γ) (d + 3)
        (⟨a', x⟩ :: ⟨b', u⟩ :: ⟨.list a', xs⟩ :: env) := by
      refine (((hE.cons ⟨.list a', xs⟩).push u).push x).sub fun e he => ?_
      simp only [List.mem_cons] at he ⊢
      rcases he with he | he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inl he
      · exact Or.inr (Or.inr he)
    obtain ⟨W₁, hs₁, hW₁⟩ := ihP (hf u (d + 1) x (d + 2)) h₂ (acc := ⟨b', u⟩) (stk := stk) hB hE₃
      (by omega)
    obtain ⟨W₂, hs₂, hW₂⟩ := ih u' v t₂ h₃
    refine ⟨1 + (W₁ + (1 + W₂)), .cons (.foldCons hT) (hs₁.trans (.cons (.pop hP) hs₂)), ?_⟩
    simp only [Trace.localCost_cons, Trace.localCost_append, Event.localCost_local, Nat.mul_add,
      Nat.mul_one]
    omega

/-- The loop clause at `fuel + 1` from both clauses at `fuel`. -/
theorem simL_succ {fuel : ℕ} (ihP : SimP O P tbl K fuel) (ihL : SimL O P tbl K fuel) :
    SimL O P tbl K (fuel + 1) := by
  intro s Γ f₁ f₂ hf x v tr he L d κ x₂ env stk hpl hE hK
  have hpl₀ := hpl
  obtain ⟨t₀, h₁, rfl⟩ := consT_eq_some.1 he
  obtain ⟨o, t₁, t₂, h₂, h₃, rfl⟩ := seqT_eq_some.1 h₁
  simp only [emit, placed_cons, placed_append, length_emit, placed_nil_iff, and_true] at hpl
  obtain ⟨-, hpush, hbody, hend⟩ := hpl
  simp only [csize] at hK
  obtain ⟨W₁, hs₁, hW₁⟩ := ihP (hf x d) h₂ (acc := ⟨s, x⟩) (stk := stk) hbody (hE.push x)
    (by omega)
  simp only [Trace.localCost_cons, Trace.localCost_append, Event.localCost_local, Nat.mul_add,
    Nat.mul_one]
  cases o with
  | none =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    refine ⟨1 + (W₁ + 1), .cons (.push hpush) (hs₁.snoc (.loopNone hend)), ?_⟩
    simp only [Trace.localCost_nil, Nat.mul_zero]
    omega
  | some s' =>
    obtain ⟨W₂, hs₂, hW₂⟩ := ihL hf h₃ hpl₀ hE (by simp only [csize]; omega)
    refine ⟨1 + (W₁ + (1 + W₂)),
      .cons (.push hpush) (hs₁.trans (.cons (.loopSome hend) hs₂)), ?_⟩
    omega

/-- The program clause at `fuel + 1` from the program clause at `fuel` and the loop clause at
`fuel + 1`, for a procedure body placed at label `0` and followed by `ret` at `Lr`. -/
theorem simP_succ {fuel : ℕ}
    (hP : ∀ x₁ : a.denote, Prog.Wf true [⟨a, x₁, 0⟩] (P Ty.denote x₁) (P Lv 0)) {Lr : ℕ}
    (hbody : Placed tbl 0 (emit 0 1 (P Lv 0) Lr)) (hret : tbl Lr = .ret)
    (hKb : csize 1 (P Lv 0) + 1 ≤ K) (ihP : SimP O P tbl K fuel)
    (hL : SimL O P tbl K (fuel + 1)) : SimP O P tbl K (fuel + 1) := by
  intro t Γ p₁ p₂ hwf v tr he L d κ env acc stk hpl hE hK
  cases hwf with
  | ret hx =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [emit, placed_singleton] at hpl
    exact ⟨1, .single (.mov hpl (hE.var hx)), by simp [csize]⟩
  | bind hp hk =>
    obtain ⟨v₁, t₁, t₂, h₁, h₂, rfl⟩ := seqT_eq_some.1 he
    simp only [emit, placed_append, placed_cons, length_emit, placed_nil_iff, and_true] at hpl
    obtain ⟨hpl₁, hpush, hpl₂, hpop⟩ := hpl
    simp only [csize] at hK ⊢
    obtain ⟨W₁, hs₁, hW₁⟩ := ihP hp h₁ (acc := acc) (stk := stk) hpl₁ hE (by omega)
    obtain ⟨W₂, hs₂, hW₂⟩ := ihP (hk v₁ d) h₂ (acc := ⟨_, v₁⟩) (stk := stk) hpl₂ (hE.push v₁)
      (by omega)
    refine ⟨W₁ + (1 + (W₂ + 1)), hs₁.trans (.cons (.push hpush) (hs₂.snoc (.pop hpop))), ?_⟩
    simp only [Trace.localCost_append, Nat.mul_add]
    omega
  | prim p hxs =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [emit, placed_singleton] at hpl
    simp only [csize] at hK ⊢
    refine ⟨_, .single (.prim hpl (argsAt_of_wf hE hxs)), ?_⟩
    rw [localCost_single]
    exact le_one_add_mul (by omega)
  | @ite _ _ c₁ c₂ _ _ _ _ hc hp hq =>
    obtain ⟨t', h₁, rfl⟩ := consT_eq_some.1 he
    simp only [emit, placed_cons, placed_append, length_emit] at hpl
    obtain ⟨hite, hplp, hplq⟩ := hpl
    simp only [csize] at hK ⊢
    simp only [Trace.localCost_cons, Event.localCost_local, Nat.mul_add, Nat.mul_one]
    cases c₁ with
    | true =>
      obtain ⟨W, hs, hW⟩ := ihP hp h₁ (acc := acc) (stk := stk) hplp hE (by omega)
      exact ⟨1 + W, .cons (.iteTrue hite (hE.var hc)) hs, by omega⟩
    | false =>
      obtain ⟨W, hs, hW⟩ := ihP hq h₁ (acc := acc) (stk := stk) hplq hE (by omega)
      exact ⟨1 + W, .cons (.iteFalse hite (hE.var hc)) hs, by omega⟩
  | @caseOption _ a' _ o₁ _ _ _ _ _ ho hp hq =>
    obtain ⟨t', h₁, rfl⟩ := consT_eq_some.1 he
    simp only [emit, placed_cons, placed_append, length_emit, placed_nil_iff, and_true] at hpl
    obtain ⟨hco, hplp, hplq, hpop⟩ := hpl
    simp only [csize] at hK ⊢
    simp only [Trace.localCost_cons, Event.localCost_local, Nat.mul_add, Nat.mul_one]
    cases o₁ with
    | none =>
      obtain ⟨W, hs, hW⟩ := ihP hp h₁ (acc := acc) (stk := stk) hplp hE (by omega)
      exact ⟨1 + W, .cons (.optNone hco (hE.var ho)) hs, by omega⟩
    | some u =>
      obtain ⟨W, hs, hW⟩ := ihP (hq u d) h₁ (acc := acc) (stk := stk) hplq (hE.push u)
        (by omega)
      exact ⟨1 + (W + 1), .cons (.optSome hco (hE.var ho)) (hs.snoc (.pop hpop)), by omega⟩
  | @caseList _ a' _ l₁ _ _ _ _ _ hl hp hq =>
    obtain ⟨t', h₁, rfl⟩ := consT_eq_some.1 he
    simp only [emit, placed_cons, placed_append, length_emit, placed_nil_iff, and_true] at hpl
    obtain ⟨hcl, hplp, hplq, hpop⟩ := hpl
    simp only [csize] at hK ⊢
    simp only [Trace.localCost_cons, Event.localCost_local, Nat.mul_add, Nat.mul_one]
    cases l₁ with
    | nil =>
      obtain ⟨W, hs, hW⟩ := ihP hp h₁ (acc := acc) (stk := stk) hplp hE (by omega)
      exact ⟨1 + W, .cons (.listNil hcl (hE.var hl)) hs, by omega⟩
    | cons x xs =>
      have hE₂ : EnvOK (⟨a', x, d⟩ :: ⟨.list a', xs, d + 1⟩ :: Γ) (d + 2)
          (⟨.list a', xs⟩ :: ⟨a', x⟩ :: env) := by
        refine ((hE.push x).push (t := .list a') xs).sub fun e he => ?_
        simp only [List.mem_cons] at he ⊢
        rcases he with he | he | he
        · exact Or.inr (Or.inl he)
        · exact Or.inl he
        · exact Or.inr (Or.inr he)
      obtain ⟨W, hs, hW⟩ := ihP (hq x d xs (d + 1)) h₁ (acc := acc) (stk := stk) hplq hE₂
        (by omega)
      exact ⟨1 + (W + 1), .cons (.listCons hcl (hE.var hl)) (hs.snoc (.pop hpop)), by omega⟩
  | @foldList _ a' b' xs₁ _ i₁ _ _ _ hxs hi hf =>
    simp only [emit, placed_cons, placed_append, length_emit, placed_nil_iff, and_true] at hpl
    obtain ⟨hm₁, hpu, hm₂, hst, hB, hpo⟩ := hpl
    simp only [csize] at hK ⊢
    obtain ⟨W, hs, hW⟩ := fold_loop O P tbl K ihP hf hst hB hpo (by omega) hE (stk := stk)
      xs₁ i₁ v tr he
    refine ⟨1 + (1 + (1 + W)), .cons (.mov hm₁ (hE.var hxs))
      (.cons (.push hpu) (.cons (.mov hm₂ ((hE.cons ⟨.list a', xs₁⟩).var hi)) hs)), ?_⟩
    omega
  | loop hx hf =>
    have hpl₀ := hpl
    simp only [emit, placed_cons] at hpl
    obtain ⟨hm, -⟩ := hpl
    obtain ⟨W, hs, hW⟩ := hL hf he hpl₀ hE hK
    refine ⟨1 + W, .cons (.mov hm (hE.var hx)) hs, ?_⟩
    simp only [csize] at hK ⊢
    omega
  | @recur _ x₁ _ _ hx =>
    obtain ⟨t', h₁, rfl⟩ := consT_eq_some.1 he
    simp only [emit, placed_singleton] at hpl
    obtain ⟨W, hs, hW⟩ := ihP (hP x₁) h₁ (acc := acc) (stk := (κ, env) :: stk) hbody
      (EnvOK.single x₁) (by omega)
    refine ⟨1 + (W + 1), .cons (.call hpl (hE.var hx)) (hs.snoc (.ret hret)), ?_⟩
    simp only [csize, Trace.localCost_cons, Event.localCost_local, Nat.mul_add, Nat.mul_one]
    omega
  | call op _ => exact Empty.elim op

/-- **Both simulation clauses hold at every fuel.** -/
theorem sim_all (hP : ∀ x₁ : a.denote, Prog.Wf true [⟨a, x₁, 0⟩] (P Ty.denote x₁) (P Lv 0))
    {Lr : ℕ} (hbody : Placed tbl 0 (emit 0 1 (P Lv 0) Lr)) (hret : tbl Lr = .ret)
    (hKb : csize 1 (P Lv 0) + 1 ≤ K) : ∀ fuel, SimP O P tbl K fuel ∧ SimL O P tbl K fuel := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro t Γ p₁ p₂ _ v tr he
      simp [eval] at he
    · intro s Γ f₁ f₂ _ x v tr he
      simp [eval] at he
  | succ fuel ih =>
    obtain ⟨ihP, ihL⟩ := ih
    have hL : SimL O P tbl K (fuel + 1) := @simL_succ _ _ O P tbl K _ ihP ihL
    exact ⟨@simP_succ _ _ O P tbl K _ hP _ hbody hret hKb ihP hL, hL⟩

end Sim

/-! ### The compiled program -/

/-- **The simulation theorem (S1).** Let `P` be a well-formed procedure over the empty signature
and `E` a well-formed entry. If `E x` runs to `v` with trace `tr` (`Runs`), then the abstract
machine on the compiled program `amCode P E` runs from the entry label, with the environment
`[x]`, any accumulator and the empty stack, to the final `halt` with `v` in the accumulator, with
total weight at most `csize 1 (E Lv 0) + amK P E * localCost tr`. -/
theorem amCode_sim {a b i t : Ty} (P : Proc Signature.empty a b) (hP : P.Wf)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t)
    (hE : ∀ (var₁ var₂ : Ty → Type) (x₁ : var₁ i) (x₂ : var₂ i),
      Prog.Wf true [⟨i, x₁, x₂⟩] (E var₁ x₁) (E var₂ x₂))
    (O : Oracle Signature.empty) {x : i.denote} {v : t.denote} {tr : Trace Signature.empty}
    (h : Runs O (P Ty.denote) (E Ty.denote x) v tr) (acc : AMVal) :
    ∃ W, Steps (amTable (amCode P E)) ⟨entryLabel P, [⟨i, x⟩], acc, []⟩
        ⟨haltLabel P E, [⟨i, x⟩], ⟨t, v⟩, []⟩ W ∧
      W ≤ csize 1 (E Lv 0) + amK P E * Trace.localCost tr := by
  obtain ⟨fuel, hf⟩ := h
  obtain ⟨hb, hr, he, -⟩ := placed_amCode P E
  obtain ⟨hS, -⟩ := sim_all O P (amTable (amCode P E)) (amK P E) (fun x₁ => hP Ty.denote Lv x₁ 0)
    hb hr (by unfold amK; omega) fuel
  exact hS (hE Ty.denote Lv x 0) hf he (EnvOK.single x) (by unfold amK; omega)

/-- `amCode_sim` for a bundled well-formed procedure. -/
theorem amCode_sim_wfProc {a b i t : Ty} (P : WfProc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t)
    (hE : ∀ (var₁ var₂ : Ty → Type) (x₁ : var₁ i) (x₂ : var₂ i),
      Prog.Wf true [⟨i, x₁, x₂⟩] (E var₁ x₁) (E var₂ x₂))
    (O : Oracle Signature.empty) {x : i.denote} {v : t.denote} {tr : Trace Signature.empty}
    (h : Runs O (P.proc Ty.denote) (E Ty.denote x) v tr) (acc : AMVal) :
    ∃ W, Steps (amTable (amCode P.proc E)) ⟨entryLabel P.proc, [⟨i, x⟩], acc, []⟩
        ⟨haltLabel P.proc E, [⟨i, x⟩], ⟨t, v⟩, []⟩ W ∧
      W ≤ csize 1 (E Lv 0) + amK P.proc E * Trace.localCost tr :=
  amCode_sim P.proc P.wf E hE O h acc

end ShortestVectorLIP.WordRAM.Bab16
