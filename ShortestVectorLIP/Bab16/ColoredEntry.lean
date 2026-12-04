import GraphIso.Wielandt.Final

/-!
# [Bab16]: a colored graph-isomorphism entry in graph-iso-lean's cost language

graph-iso-lean (vendored in `GraphIsoLean/`, see its `NOTICE`) decides isomorphism of uncolored
graphs: its entry `GraphIso.Main.giEntry` encodes two graphs on `n` vertices as strings on the
`N = n + n·n` points of `GraphIso.Main.ptEquiv` (the vertices, then the ordered pairs), with `0`
at every vertex and the adjacency bit at every pair, and solves string isomorphism under the lift
`GraphIso.Main.liftPerm n` of `Sym(n)`. The lift never moves a vertex point to a pair point, so
the letters at the vertices may be arbitrary: writing a color key there turns string isomorphism
into isomorphism of vertex-colored (directed) graphs. This file does that without changing any
vendored file. It reuses the unconditional headline `GraphIso.Wielandt.mainSolve_final` (string
isomorphism under any permutation group, in time `2^{O((log N)⁸)}`) and the encoding pieces of
`giEntry`, so the program to be compiled is graph-iso-lean's closed solver `qpSolver 192 181`
together with the small entry below.

* `cStr n adj key`: the string of a digraph on `Fin n` with vertex keys (`denote_cStr_pt`), and
  its layout (`size_cStr`, `get_cStr_vertex`, `get_cStr_pair`: the `n` keys, then the `n²`
  adjacency bits in the order `u n + v`).
* `iso_cStr`: in the image of the lift, with the identity as representative and the whole domain
  as window, the solutions are exactly the lifts of the colored isomorphisms `CIso`.
* `isSome_iff_of_ansOK`: a correct answer is `some` exactly when the solution set is nonempty.
* The entry `babEntryPre D` (over graph-iso-lean's group signature) on `((n₁, x), (n₂, y))`:
  `false` unless `n₁ = n₂`; otherwise the window, the identity and the generators of the lifted
  `Sym(n)` as in `giEntry`, then `miniEntry` on the strings `x`, `y`, then `isSome` of the answer.
  `babEntry` is it with the Schreier–Sims implementations substituted: a program over the empty
  signature with no backend call, inside the procedure type of `qpSolver`. Well formed:
  `babEntryPre_wf`, `babEntry_wf`.
* `babEntryPre_runs_eq` (equal sizes) and `babEntryPre_runs_ne` (unequal sizes) give its runs
  under graph-iso-lean's Schreier–Sims context; `babEntry_runs_of` closes them by substitution.
-/

namespace ShortestVectorLIP.Bab16

open Equiv GraphIso GraphIso.Cost GraphIso.Main GraphIso.Sims

/-! ### Colored strings -/

section Strings

/-- The colored string of a digraph on `Fin n` with adjacency `adj` and vertex keys `key`, on the
`n + n·n` points of `ptEquiv n`: `key u` at the vertex `u`, and the adjacency bit of `(u, v)` at
the pair point `n + (v + n u)`. -/
def cStr (n : ℕ) (adj : Fin n → Fin n → Bool) (key : Fin n → ℕ) : StrData :=
  Array.ofFn fun p : Fin (gN n) =>
    Sum.elim key (fun e : Fin n × Fin n => (adj e.1 e.2).toNat) ((ptEquiv n).symm p)

variable {n : ℕ} (adj : Fin n → Fin n → Bool) (key : Fin n → ℕ)

theorem size_cStr : (cStr n adj key).size = n + n * n := Array.size_ofFn

theorem denote_cStr_pt (s : Fin n ⊕ (Fin n × Fin n)) :
    StrData.denote (gN n) (cStr n adj key) (ptEquiv n s) =
      Sum.elim key (fun e : Fin n × Fin n => (adj e.1 e.2).toNat) s := by
  change get (cStr n adj key) (ptEquiv n s) = _
  rw [cStr, get_ofFn, Equiv.symm_apply_apply]

/-- The key of the vertex `u` is at position `u`. -/
theorem get_cStr_vertex (u : Fin n) : GraphIso.get (cStr n adj key) u = key u := by
  have h := denote_cStr_pt adj key (.inl u)
  change get _ ((ptEquiv n (.inl u) : Fin (gN n)) : ℕ) = _ at h
  rwa [ptEquiv_inl] at h

/-- The adjacency bit of `(u, v)` is at position `n + (u n + v)`. -/
theorem get_cStr_pair (u v : Fin n) :
    GraphIso.get (cStr n adj key) (n + ((u : ℕ) * n + v)) = (adj u v).toNat := by
  have h := denote_cStr_pt adj key (.inr (u, v))
  change get _ ((ptEquiv n (.inr (u, v)) : Fin (gN n)) : ℕ) = _ at h
  rw [ptEquiv_inr] at h
  rw [show (u : ℕ) * n + v = v + n * u by ring]
  exact h

/-- Past the end the string reads `0`. -/
theorem get_cStr_of_le {p : ℕ} (hp : n + n * n ≤ p) : GraphIso.get (cStr n adj key) p = 0 := by
  exact get_of_size_le (by rw [size_cStr]; exact hp)

end Strings

/-! ### The reduction -/

section Reduction

variable {n : ℕ}

/-- A colored isomorphism of digraphs on `Fin n` with keys: `φ` preserves adjacency and keys. -/
def CIso (n : ℕ) (a b : Fin n → Fin n → Bool) (kx ky : Fin n → ℕ) (φ : Perm (Fin n)) : Prop :=
  (∀ u v, b (φ u) (φ v) = a u v) ∧ ∀ u, ky (φ u) = kx u

/-- **The colored reduction**: on the whole domain, in the image of the lift with the identity as
representative, the solutions are the lifts of the colored isomorphisms. -/
theorem iso_cStr (a b : Fin n → Fin n → Bool) (kx ky : Fin n → ℕ) :
    iso Set.univ 1 (liftPerm n).range (StrData.denote (gN n) (cStr n a kx))
        (StrData.denote (gN n) (cStr n b ky)) = liftPerm n '' {φ | CIso n a b kx ky φ} := by
  ext g
  rw [GraphIso.mem_iso, inv_one, one_mul]
  constructor
  · rintro ⟨⟨φ, rfl⟩, hm⟩
    refine ⟨φ, ⟨fun u v => ?_, fun u => ?_⟩, rfl⟩
    · have h := hm (ptEquiv n (.inr (u, v))) (Set.mem_univ _)
      rw [denote_cStr_pt, liftPerm_apply, denote_cStr_pt] at h
      simp only [Sum.map_inr, Prod.map_apply, Sum.elim_inr] at h
      cases hb : b (φ u) (φ v) <;> cases ha : a u v <;> simp_all
    · have h := hm (ptEquiv n (.inl u)) (Set.mem_univ _)
      rw [denote_cStr_pt, liftPerm_apply, denote_cStr_pt] at h
      simp only [Sum.map_inl, Sum.elim_inl] at h
      exact h.symm
  · rintro ⟨φ, ⟨hadj, hkey⟩, rfl⟩
    refine ⟨⟨φ, rfl⟩, fun p _ => ?_⟩
    obtain ⟨s, rfl⟩ := (ptEquiv n).surjective p
    rw [denote_cStr_pt, liftPerm_apply, denote_cStr_pt]
    rcases s with u | ⟨u, v⟩
    · simp only [Sum.map_inl, Sum.elim_inl, hkey]
    · simp only [Sum.map_inr, Prod.map_apply, Sum.elim_inr, hadj]

/-- A correct answer is `some` exactly when there is a solution. -/
theorem isSome_iff_of_ansOK {D : Ty} {DV : ℕ → GensData → D.denote → Prop} {N : ℕ}
    {W : Set (Fin N)} {σ : Perm (Fin N)} {G : Subgroup (Perm (Fin N))} {x y : Fin N → ℕ}
    {ans : AnswerData D} (h : AnsOK DV N W σ G x y ans) :
    ans.isSome = true ↔ (iso W σ G x y).Nonempty := by
  rcases ans with _ | ⟨τ, H⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Set.not_nonempty_iff_eq_empty]
    exact h
  · simp only [Option.isSome_some, true_iff]
    rw [← h.2.2.2]
    exact ⟨PermData.denote N τ, 1, (GensData.denote N H.gens).one_mem, mul_one _⟩

/-- The colored decision: a correct answer for the colored strings is `some` exactly when there
is a colored isomorphism. -/
theorem isSome_iff_cIso {a b : Fin n → Fin n → Bool} {kx ky : Fin n → ℕ}
    {ans : AnswerData Ty.unit}
    (h : AnsOK ssDV (gN n) Set.univ 1 (liftPerm n).range (StrData.denote (gN n) (cStr n a kx))
      (StrData.denote (gN n) (cStr n b ky)) ans) :
    ans.isSome = true ↔ ∃ φ, CIso n a b kx ky φ := by
  rw [isSome_iff_of_ansOK h, iso_cStr, Set.image_nonempty]
  rfl

end Reduction

/-! ### The entry -/

/-- The input: for each of the two graphs, its number of vertices and its string. -/
abbrev Ty.babInput : Ty := .prod (.prod .nat Ty.str) (.prod .nat Ty.str)

section Programs

variable {S : Signature} {rec : Ty × Ty} {var : Ty → Type}

/-- `true` for `some`, `false` for `none`. -/
def isSomeProg {a : Ty} (o : var (.option a)) : Prog S rec var .bool :=
  .caseOption o (.op0 (.boolLit false)) fun _ => .op0 (.boolLit true)

end Programs

/-- **The colored decision entry**, over graph-iso-lean's group signature. From
`((n₁, x), (n₂, y))`: `false` unless `n₁ = n₂`; otherwise, with `n = n₁` and `N = n + n · n`,
the window of all points, the identity and the generators of the lift of `Sym(n)` (as in
`giEntry`), then the mini procedure's entry on the strings `x`, `y` (one `generate`, then the
recursion), and `true` exactly when it returns a coset. -/
def babEntryPre (D : Ty) : (var : Ty → Type) → var Ty.babInput →
    Prog (groupSig D) (hinstTy D, Ty.answer D) var .bool := fun var inp =>
  .bind (.op1 .fst inp) fun g₁ => .bind (.op1 .snd inp) fun g₂ =>
  .bind (.op1 .fst g₁) fun n => .bind (.op1 .snd g₁) fun x =>
  .bind (.op1 .fst g₂) fun n₂ => .bind (.op1 .snd g₂) fun y =>
  .bind (.op2 .natEq n n₂) fun same =>
  .ite same
    (.bind (offProg n) fun o =>
     .bind (GraphIso.Graph.mulProg n n) fun nn => .bind (.op2 .add n nn) fun N =>
     .bind (.op1 .range N) fun pts => .bind (Programs.mkWindow N pts) fun w =>
     .bind (Programs.permOne N) fun σ => .bind (gensProg n N o) fun gs =>
     .bind (.op2 .pair x y) fun xy => .bind (.op2 .pair N gs) fun ng =>
     .bind (.op2 .pair σ ng) fun r₂ => .bind (.op2 .pair w r₂) fun r₁ =>
     .bind (.op2 .pair xy r₁) fun inst =>
     .bind (miniEntry D var inst) fun ans =>
     isSomeProg ans)
    (.op0 (.boolLit false))

theorem babEntryPre_wf {D : Ty} {var₁ var₂ : Ty → Type} (x₁ : var₁ Ty.babInput)
    (x₂ : var₂ Ty.babInput) :
    Prog.Wf true [⟨Ty.babInput, x₁, x₂⟩] (babEntryPre D var₁ x₁) (babEntryPre D var₂ x₂) := by
  unfold babEntryPre offProg offElemProg GraphIso.Graph.mulProg Programs.mkWindow
    Programs.permOne gensProg rotFProg rotIProg swFProg succProg predProg liftDataProg
    liftArrProg liftStepProg liftElemProg miniEntry isSomeProg Programs.mapList
  prog_wf

/-- **The closed colored decision entry**: `babEntryPre` with the Schreier–Sims implementations
substituted. A program over the empty signature (no backend call), inside the procedure type of
`qpSolver 192 181`; it is what the word-RAM compiler translates, together with that solver. -/
def babEntry (var : Ty → Type) (x : var Ty.babInput) :
    Prog Signature.empty (hinstTy Ty.unit, Ty.answer Ty.unit) var .bool :=
  (babEntryPre Ty.unit var x).subst ssImpl

/-- `babEntry` is well formed. -/
theorem babEntry_wf (var₁ var₂ : Ty → Type) (x₁ : var₁ Ty.babInput) (x₂ : var₂ Ty.babInput) :
    Prog.Wf true [⟨Ty.babInput, x₁, x₂⟩] (babEntry var₁ x₁) (babEntry var₂ x₂) :=
  (babEntryPre_wf x₁ x₂).subst ssImpl_wf

/-! ### Runs -/

section Runs

variable {S : Signature} {a b : Ty} {X : Ctx S} {body : a.denote → Prog S (a, b) Ty.denote b}

theorem RunsWithin.isSomeProg {c : Ty} (o : Option c.denote) :
    RunsWithin X body (Bab16.isSomeProg (a := c) o) o.isSome 2 := by
  rcases o with _ | v
  · exact RunsWithin.mono (RunsWithin.caseOption_none (RunsWithin.prim _ _))
      (by simp [Prim.cost])
  · exact RunsWithin.mono (RunsWithin.caseOption_some (RunsWithin.prim _ _))
      (by simp [Prim.cost])

end Runs

/-- The property of the constant of `mainSolve_final`: the main procedure (`qpSolver 192 181`
before substitution) answers every valid plain instance correctly within
`genCost N |gs| + 2^{c (λ(N) + 1)⁸}`. -/
def MainBound (c : ℕ) : Prop :=
  ∀ {xy : StrData × StrData} {w : WinData} {σd : PermData} {N : ℕ} {gs : GensData},
    w.Valid N → σd.Valid N → GensData.AllValid N gs →
    IsInvariant (GensData.denote N gs) (w.denote N) →
    ∃ ans : AnswerData Ty.unit,
      RunsWithin ssCtx (mainBody (thrQP 192 181) Ty.denote)
        (mainEntry Ty.unit Ty.denote (xy, w, σd, N, gs)) ans
        (genCost N gs.length + 2 ^ (c * (Recursion.lam N + 1) ^ 8)) ∧
      AnsOK ssDV N (w.denote N) (σd.denote N) (gs.denote N) (xy.1.denote N) (xy.2.denote N) ans

/-- `mainSolve_final`: some constant has `MainBound`. -/
theorem exists_mainBound : ∃ c, MainBound c := GraphIso.Wielandt.mainSolve_final

/-- The cost of the entry outside the main procedure, on equal sizes. -/
def babOverhead (n : ℕ) : ℕ := offCost n + (3 * n + 2) + 10 * gN n + gensCost n + 31

theorem babOverhead_le_encCost (n : ℕ) : babOverhead n ≤ encCost n := by
  unfold babOverhead encCost strCost
  omega

/-- **The entry on equal sizes**: it returns whether a correct answer of the main procedure on
the strings `x`, `y` under the lift of `Sym(n)` is a coset. -/
theorem babEntryPre_runs_eq {c : ℕ} (hc : MainBound c) (n : ℕ) (x y : StrData) :
    ∃ ans : AnswerData Ty.unit,
      RunsWithin ssCtx (mainBody (thrQP 192 181) Ty.denote)
        (babEntryPre Ty.unit Ty.denote ((n, x), (n, y))) ans.isSome
        (babOverhead n +
          (genCost (gN n) (gensData n).length + 2 ^ (c * (Recursion.lam (gN n) + 1) ^ 8))) ∧
      AnsOK ssDV (gN n) Set.univ 1 (liftPerm n).range (StrData.denote (gN n) x)
        (StrData.denote (gN n) y) ans := by
  obtain ⟨hw, hσ, hgs, hinv⟩ := giInst_valid n
  obtain ⟨ans, hrun, hok⟩ := hc (xy := (x, y)) hw hσ hgs hinv
  rw [WinData.denote_univ, PermData.denote_one, gensData_denote] at hok
  refine ⟨ans, ?_, hok⟩
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_with Sims.RunsWithin.ite_pos (by simp [Prim.eval]) _
    run_step (Main.RunsWithin.offProg n)
    run_step (GraphIso.Graph.RunsWithin.mulProg n n)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Programs.RunsWithin.mkWindow _ _)
    run_step (Programs.RunsWithin.permOne _)
    run_step (Main.RunsWithin.gensProg n)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step hrun
    exact RunsWithin.isSomeProg (c := Ty.coset Ty.unit) ans
  case hc =>
    simp only [Prim.cost, Prim.eval, Args.head_cons, List.length_range, babOverhead, gN]
    omega

/-- **The entry on unequal sizes** returns `false` within `10` steps. -/
theorem babEntryPre_runs_ne {X : Ctx (groupSig Ty.unit)}
    {body : (hinstTy Ty.unit).denote →
      Prog (groupSig Ty.unit) (hinstTy Ty.unit, Ty.answer Ty.unit) Ty.denote (Ty.answer Ty.unit)}
    {n₁ n₂ : ℕ} (h : n₁ ≠ n₂) (x y : StrData) :
    RunsWithin X body (babEntryPre Ty.unit Ty.denote ((n₁, x), (n₂, y))) false 10 := by
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_with Sims.RunsWithin.ite_neg (by simp [Prim.eval, h]) _
    exact RunsWithin.prim _ _
  case hc =>
    simp only [Prim.cost]
    omega

/-- **Closing a run by substitution**: a run of `babEntryPre` under the Schreier–Sims context
gives a run of `babEntry` in `qpSolver 192 181` over the empty signature, with at most the same
local cost. -/
theorem babEntry_runs_of {x : Ty.babInput.denote} {v : Bool} {c : ℕ}
    (h : RunsWithin ssCtx (mainBody (thrQP 192 181) Ty.denote) (babEntryPre Ty.unit Ty.denote x)
      v c) :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O ((qpSolver 192 181).proc Ty.denote) (babEntry Ty.denote x) v tr ∧
        Trace.localCost tr ≤ c := by
  obtain ⟨tr, hr, hc, hpre⟩ := h
  obtain ⟨tr', hr', hc'⟩ := Runs.subst ssImpl_implements hr hpre
  refine ⟨tr', hr', ?_⟩
  rw [Trace.cost_empty] at hc'
  exact hc'.trans hc

end ShortestVectorLIP.Bab16
