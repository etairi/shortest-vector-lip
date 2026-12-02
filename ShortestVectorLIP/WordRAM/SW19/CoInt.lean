import ShortestVectorLIP.WordRAM.SW19.CoApiLayout
import ShortestVectorLIP.Algorithm.SW19.SizesCalls

/-!
# [SW19, Lemma 8] on the word RAM: CL_Int as a coroutine (M9, W3)

One step of CL_Int (`clInt`, `Algorithm/SW19/CLInt.lean`) as the coroutine of procedure `2` of the
one coroutine of [SW19] (`WordRAM/SW19/CoApi.lean`), the representation of its state, and the
Level-F facts used by its word-RAM transitions (`WordRAM/SW19/CoInt*.lean`). It proves no numbered
statement of [SW19] or of the paper.

## The coroutine (`intCo O`)

CL_Int on `(Θτ, Δρ)` over `Fin N` makes one request, CL_Diag on `(V, Δ_Uρ_U)` over `Fin (N + N)`
with `Δ_Uρ_U = double O T D`, and returns the induced labeling coset `Λ↓V` of the answer `Λ`
(read at the degree `N + N` with `Ans.get`). Its only state is the degree `N`.

## Main results

* `intCo_computes : ProcComputes O 2 (intCo O) (fun _ => 1)`, `intProc O : ProcCo O 2`;
* `calls_intCo`: **its requests are exactly those of F8's `sw19Calls`**
  (`calls_intCo_eq_sw19Calls`),
  i.e. the Level-F list `intCalls` mapped to requests;
* `suspensions_intCo`: the one suspension, in state `N`;
* `intStateRep`: the state `N` is the frame `[2, 0, N]`;
* `val_induceV_eq_card`: the induced labeling counts, `induceV σ a = #{b < N | σ(b) < σ(a)}` (the
  word-RAM code `InduceVW` computes it with a double loop).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle)

/-- **CL_Int as a coroutine**: the request of CL_Diag at `(V, Δ_Uρ_U)` over `Fin (N + N)`, in
state `N`; resumed with the answer `a`, the induced labeling coset `(a.get (N + N))↓V`. -/
def intCo : GStepCo Req Req Ans where
  σ := ℕ
  start
    | .int N T D => .call (.diag N Finset.univ (double O T D)) N
    | _ => .done sw19Ans₀
  resume N a := .done ⟨N, CLInt.inducedV (a.get (N + N))⟩

variable {O}

/-- The first transition on a request of CL_Int. -/
theorem intCo_start_int (N : ℕ) (T D : LCoset N) :
    (intCo O).start (.int N T D) = .call (.diag N Finset.univ (double O T D)) N :=
  rfl

/-- Resuming CL_Int. -/
theorem intCo_resume (N : ℕ) (a : Ans) :
    (intCo O).resume N a = .done ⟨N, CLInt.inducedV (a.get (N + N))⟩ :=
  rfl

/-- **CL_Int computes the step on its requests**, with one request. -/
theorem intCo_computes : ProcComputes O 2 (intCo O) (fun _ => 1) := by
  intro f r hr
  cases r with
  | int N T D => rfl
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **CL_Int as procedure `2`.** -/
def intProc (O : MembershipOracle) : ProcCo O 2 :=
  ⟨intCo O, fun _ => 1, intCo_computes⟩

/-- **The requests of CL_Int are the Level-F request list** `intCalls`, mapped to requests. -/
theorem calls_intCo (f : Req → Ans) (N : ℕ) (T D : LCoset N) :
    GYield.calls (intCo O).resume f 1 ((intCo O).start (.int N T D)) =
      (intCalls (double O) N T D).map (fun q => Req.diag N q.1 q.2) :=
  rfl

/-- **The requests of CL_Int are those of F8's `sw19Calls`.** -/
theorem calls_intCo_eq_sw19Calls (f : Req → Ans) (N : ℕ) (T D : LCoset N) :
    GYield.calls (intCo O).resume f 1 ((intCo O).start (.int N T D)) =
      sw19Calls O f (.int N T D) :=
  rfl

/-- **The suspension of CL_Int**: the request of CL_Diag, in state `N`. -/
theorem suspensions_intCo (f : Req → Ans) (N : ℕ) (T D : LCoset N) :
    GYield.suspensions (intCo O).resume f 1 ((intCo O).start (.int N T D)) =
      [(.diag N Finset.univ (double O T D), N)] :=
  rfl

/-- Every suspended state of CL_Int at `(Θτ, Δρ)` over `Fin N` is `N`. -/
theorem mem_suspensions_intCo (f : Req → Ans) (N : ℕ) (T D : LCoset N) (p : Req × (intCo O).σ)
    (hp : p ∈ GYield.suspensions (intCo O).resume f 1 ((intCo O).start (.int N T D))) :
    p = (.diag N Finset.univ (double O T D), N) := by
  rw [suspensions_intCo] at hp
  exact List.mem_singleton.1 hp

end LevelF

/-! ### The state in memory -/

section State

/-- **The state `N` of CL_Int** at `p`: the frame `[2, 0, N]` (procedure, kind, degree). -/
def IntStateAt (_w : ℕ) (m : ℕ → ℕ) (p : ℕ) (N : ℕ) (f : ℕ) : Prop :=
  p + 2 < f ∧ m p = 2 ∧ m (p + 1) = 0 ∧ m (p + 2) = N

/-- The states of CL_Int as a memory representation. -/
def intStateRep (O : MembershipOracle) : MemRep (intCo O).σ where
  At := IntStateAt
  mono_mem {_ _ _ _ _ _} h hm :=
    ⟨h.1, by rw [hm _ (by have := h.1; omega), h.2.1],
      by rw [hm _ (by have := h.1; omega), h.2.2.1], by rw [hm _ h.1, h.2.2.2]⟩
  mono {_ _ _ _ _ _} h hf := ⟨by have := h.1; omega, h.2⟩

/-- The first cell of a state record of CL_Int is the procedure `2`. -/
theorem intStateRep_tag {O : MembershipOracle} {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {s : (intCo O).σ}
    {f : ℕ} (h : (intStateRep O).At w m p s f) : p < f ∧ m p = 2 :=
  ⟨by have := h.1; omega, h.2.1⟩

end State

/-! ### The induced labeling by counting -/

section Count

open Equiv

/-- One more index in a counting filter. -/
theorem int_card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ((Finset.range (b + 1)).filter p).card =
      ((Finset.range b).filter p).card + if p b then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hb : p b
  · rw [ite_eq_left hb, ite_eq_left hb, Finset.card_insert_of_notMem]
    simp
  · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero]

/-- A filter over `Fin N` counted over `range N`. -/
theorem int_card_filter_univ_eq {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (p' : ℕ → Prop)
    [DecidablePred p'] (h : ∀ i : Fin N, p i ↔ p' i) :
    (Finset.univ.filter p).card = ((Finset.range N).filter p').card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, (h i).1 hi⟩
  · rintro ⟨hj, hp⟩
    exact ⟨⟨j, hj⟩, (h ⟨j, hj⟩).2 hp, rfl⟩

/-- **The induced labeling counts**: `σ↓V (a)` is the number of `b < N` with `σ(v_b) < σ(v_a)`,
for any `g` listing the values `σ(v_b)`. -/
theorem val_induceV_eq_card {N : ℕ} (σ : Perm (Fin (N + N))) (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < N), g j = (σ (Fin.castAdd N ⟨j, hj⟩) : ℕ)) (a : Fin N) :
    (CLInt.induceV σ a : ℕ) = ((Finset.range N).filter (fun j => g j < g a)).card := by
  rw [CLInt.val_induceV_apply, CLInt.rankIn, liftV, Finset.map_map, Finset.filter_map,
    Finset.card_map]
  refine int_card_filter_univ_eq _ _ fun i => ?_
  simp only [Function.comp_apply, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
    Equiv.toEmbedding_apply]
  rw [hg i i.2, hg a a.2, Fin.lt_def]

end Count

end ShortestVectorLIP.WordRAM.SW19W
