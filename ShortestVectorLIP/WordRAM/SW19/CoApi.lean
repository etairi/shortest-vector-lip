import ShortestVectorLIP.Algorithm.SW19.Oracle

/-!
# [SW19] on the word RAM: the coroutine interface, Level F (M9, W-API)

The word RAM has no recursion, so the recursion of [SW19] (arXiv:1806.07466v2, Thm. 17), tied by
fuel at Level F (`sw19Step O`, `Algorithm/SW19/Oracle.lean`), runs on the generic explicit-stack
machine of `Algorithm/GenCoroutine.lean` and its word-RAM driver `WordRAM/Machine/GDriver.lean`
(plan D2). That needs **one** coroutine `GStepCo Req Req Ans` computing `sw19Step O`. This file fixes
how it is assembled from one coroutine per procedure, so that the procedures can be implemented
separately (stages W3–W6). It proves no numbered statement of [SW19] or of the paper.

## The procedures and their coroutines

The procedure of a request is its rank `Req.rank` (`Algorithm/SW19/Knot.lean`): `0` CL_Point,
`1` CL_Diag, `2` CL_Int, `3` CL_Hyper, `4` CL_Set, `5` CL_Object. A procedure `i` is a coroutine
`c : GStepCo Req Req Ans` with its own state type `c.σ`, together with a bound on its number of
requests; it computes the step on the requests of rank `i` (`ProcComputes`, packaged as
`ProcCo O i`):

`∀ f r, r.rank = i → GYield.run c.resume f (N r) (c.start r) = some (sw19Step O f r)`.

As `sw19Step O` reads the answers through `Ans.get`, so must the coroutines (an answer of the wrong
degree reads as `(1, [])`); every answer is requested once and reused.

* `sumCo cs`: the one coroutine, with states `Σ i, (cs i).σ`; it starts a request with the
  procedure of its rank and resumes a state `⟨i, s⟩` with procedure `i`. `sumCo_computes`: if every
  `cs i` computes the step on the requests of rank `i`, then `sumCo cs` computes `sw19Step O`.
  `run_sumCo`, `calls_sumCo`, `suspensions_sumCo`: its runs, requests and suspensions are those of
  the procedure of the request.
* `procFamily`, `boundFamily`, `sw19Co`, `sw19Co_computes`: the family of six procedures (indices
  `≥ 6` get `nullCo`, which no request reaches).
* `coMapSt g y`: an outcome with its state relabeled by `g` (`run_coMapSt`, `calls_coMapSt`,
  `suspensions_coMapSt`), used by `sumCo` and inside procedures that embed shared states.

## Requests

* `reqD r`: the allowed labelings `Δρ` of `r`; `withD r c`: the request with the allowed coset
  replaced by `c` (instance kept); `reqObj r`: the object `(emb x, Δρ)` of `r`
  (`HFObj.pair (emb x) D.1 D.2` for the embedding of its procedure); `brKey O r Λ`: the key
  `cform (ser O) (reqObj r) Λ` of the canonical form under an answer `Λ`.

## The branch loop (shared by CL_Diag and CL_Hyper)

The transitive cases of [SW19, Lemmas 5 and 12] keep the instance and split `Δρ` into branches:
`merge (minSel (cform ser (emb x, Δρ)) [g (withD r c) | c ∈ bs])`. `BranchSt` (the request, the
branches, the index of the branch awaited, the answers so far, most recent first) is the state of
that loop; `branchStart`, `branchResume` are its transitions and `run_branch`, `calls_branch`,
`mem_suspensions_branch` its run, requests and suspended states.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19

/-! ### Requests -/

section Requests

/-- The allowed labelings `Δρ` of a request. -/
def reqD : (r : Req) → LCoset r.deg
  | .point _ _ D => D
  | .diag _ _ D => D
  | .int _ _ D => D
  | .hyper _ _ D => D
  | .set _ _ D => D
  | .obj _ _ D => D

/-- **The request with its allowed coset replaced by `c`**, the instance kept (the requests of the
transitive cases of CL_Diag and CL_Hyper). -/
def withD : (r : Req) → LCoset r.deg → Req
  | .point N v _, c => .point N v c
  | .diag n A _, c => .diag n A c
  | .int N T _, c => .int N T c
  | .hyper N x _, c => .hyper N x c
  | .set N x _, c => .set N x c
  | .obj N X _, c => .obj N X c

/-- Replacing the allowed coset keeps the ground set. -/
@[simp]
theorem deg_withD (r : Req) (c : LCoset r.deg) : (withD r c).deg = r.deg := by
  cases r <;> rfl

/-- Replacing the allowed coset keeps the procedure. -/
@[simp]
theorem rank_withD (r : Req) (c : LCoset r.deg) : (withD r c).rank = r.rank := by
  cases r <;> rfl

/-- The procedures are numbered `0, …, 5`. -/
theorem rank_le_five (r : Req) : r.rank ≤ 5 := by
  cases r <;> simp [Req.rank]

/-- **The object of a request**: `(emb x, Δρ)` for the instance embedding of its procedure. -/
def reqObj : (r : Req) → HFObj r.deg
  | .point _ v D => HFObj.pair (pointEmb v) D.1 D.2
  | .diag _ A D => HFObj.pair (diagEmb A) D.1 D.2
  | .int _ T D => HFObj.pair (intEmb T) D.1 D.2
  | .hyper _ x D => HFObj.pair (hyperEmb x) D.1 D.2
  | .set _ x D => HFObj.pair (setEmb x) D.1 D.2
  | .obj _ X D => HFObj.pair (objEmb X) D.1 D.2

/-- **The key of the canonical form** of the object of `r` under an answer `Λ`:
`ser ((emb x, Δρ)^{Λ.1})` (`cform`). -/
def brKey (O : MembershipOracle) (r : Req) (Λ : LCoset r.deg) : List ℕ :=
  cform (ser O) (reqObj r) Λ

end Requests

/-! ### Relabeling the states of outcomes -/

section MapSt

variable {σ σ' Q A : Type}

/-- The outcome `y` with its state relabeled by `g`. -/
def coMapSt (g : σ → σ') : GYield σ Q A → GYield σ' Q A
  | .call r s => .call r (g s)
  | .done a => .done a

@[simp]
theorem coMapSt_call (g : σ → σ') (r : Q) (s : σ) :
    coMapSt g (.call r s : GYield σ Q A) = .call r (g s) :=
  rfl

@[simp]
theorem coMapSt_done (g : σ → σ') (a : A) : coMapSt g (.done a : GYield σ Q A) = .done a :=
  rfl

variable {resume : σ → A → GYield σ Q A} {resume' : σ' → A → GYield σ' Q A} {g : σ → σ'}

/-- **Runs from a relabeled outcome** are runs from the outcome, when the resume functions
correspond along `g`. -/
theorem run_coMapSt (hg : ∀ s a, resume' (g s) a = coMapSt g (resume s a)) (f : Q → A) :
    ∀ (k : ℕ) (y : GYield σ Q A), GYield.run resume' f k (coMapSt g y) = GYield.run resume f k y
  | _, .done a => by simp
  | 0, .call _ _ => rfl
  | k + 1, .call r s => by
    rw [coMapSt_call, GYield.run_succ_call, GYield.run_succ_call, hg]
    exact run_coMapSt hg f k _

/-- The requests from a relabeled outcome. -/
theorem calls_coMapSt (hg : ∀ s a, resume' (g s) a = coMapSt g (resume s a)) (f : Q → A) :
    ∀ (k : ℕ) (y : GYield σ Q A),
      GYield.calls resume' f k (coMapSt g y) = GYield.calls resume f k y
  | _, .done a => by simp
  | 0, .call _ _ => rfl
  | k + 1, .call r s => by
    rw [coMapSt_call, GYield.calls_succ_call, GYield.calls_succ_call, hg]
    exact congrArg _ (calls_coMapSt hg f k _)

/-- The suspensions from a relabeled outcome are the relabeled suspensions. -/
theorem suspensions_coMapSt (hg : ∀ s a, resume' (g s) a = coMapSt g (resume s a))
    (f : Q → A) : ∀ (k : ℕ) (y : GYield σ Q A),
      GYield.suspensions resume' f k (coMapSt g y) =
        (GYield.suspensions resume f k y).map fun p => (p.1, g p.2)
  | _, .done a => by simp
  | 0, .call _ _ => rfl
  | k + 1, .call r s => by
    rw [coMapSt_call, GYield.suspensions_succ_call, GYield.suspensions_succ_call, hg,
      List.map_cons]
    exact congrArg _ (suspensions_coMapSt hg f k _)

end MapSt

/-! ### The one coroutine -/

section Sum

/-- **The one coroutine of [SW19]**, from a coroutine `cs i` for each procedure `i`: the states are
`Σ i, (cs i).σ`; a request starts the coroutine of its rank, and a state `⟨i, s⟩` resumes `cs i`. -/
def sumCo (cs : ℕ → GStepCo Req Req Ans) : GStepCo Req Req Ans where
  σ := Σ i : ℕ, (cs i).σ
  start r := coMapSt (Sigma.mk r.rank) ((cs r.rank).start r)
  resume s a := coMapSt (Sigma.mk s.1) ((cs s.1).resume s.2 a)

variable (cs : ℕ → GStepCo Req Req Ans)

/-- The resumption of `sumCo` on a state of procedure `i`. -/
theorem sumCo_resume_mk (i : ℕ) (s : (cs i).σ) (a : Ans) :
    (sumCo cs).resume ⟨i, s⟩ a = coMapSt (Sigma.mk i) ((cs i).resume s a) :=
  rfl

/-- **The runs of the one coroutine** are those of the procedure of the request. -/
theorem run_sumCo (f : Req → Ans) (k : ℕ) (r : Req) :
    GYield.run (sumCo cs).resume f k ((sumCo cs).start r) =
      GYield.run (cs r.rank).resume f k ((cs r.rank).start r) :=
  run_coMapSt (fun s a => sumCo_resume_mk cs r.rank s a) f k _

/-- The requests of the one coroutine are those of the procedure of the request. -/
theorem calls_sumCo (f : Req → Ans) (k : ℕ) (r : Req) :
    GYield.calls (sumCo cs).resume f k ((sumCo cs).start r) =
      GYield.calls (cs r.rank).resume f k ((cs r.rank).start r) :=
  calls_coMapSt (fun s a => sumCo_resume_mk cs r.rank s a) f k _

/-- The suspensions of the one coroutine are those of the procedure of the request, with the
states tagged by the procedure. -/
theorem suspensions_sumCo (f : Req → Ans) (k : ℕ) (r : Req) :
    GYield.suspensions (sumCo cs).resume f k ((sumCo cs).start r) =
      (GYield.suspensions (cs r.rank).resume f k ((cs r.rank).start r)).map
        fun p => (p.1, (⟨r.rank, p.2⟩ : (sumCo cs).σ)) :=
  suspensions_coMapSt (fun s a => sumCo_resume_mk cs r.rank s a) f k _

/-- **A procedure computes the step on its requests**: on every request of rank `i`, the coroutine
`c` returns `sw19Step O f r` within `N r` requests, whatever the answers `f` are. -/
def ProcComputes (O : MembershipOracle) (i : ℕ) (c : GStepCo Req Req Ans) (N : Req → ℕ) :
    Prop :=
  ∀ (f : Req → Ans) (r : Req), r.rank = i →
    GYield.run c.resume f (N r) (c.start r) = some (sw19Step O f r)

/-- **The one coroutine computes the step** if every procedure computes it on its requests. -/
theorem sumCo_computes {O : MembershipOracle} {Ns : ℕ → Req → ℕ}
    (h : ∀ i, ProcComputes O i (cs i) (Ns i)) :
    (sumCo cs).Computes (sw19Step O) (fun r => Ns r.rank r) := by
  intro f r
  rw [run_sumCo]
  exact h r.rank f r rfl

/-- The requests of the one coroutine, as seen by the machine (`GStepCo.callsOf`). -/
theorem callsOf_sumCo (Ns : ℕ → Req → ℕ) (f : Req → Ans) (r : Req) :
    (sumCo cs).callsOf f (fun r => Ns r.rank r) r =
      GYield.calls (cs r.rank).resume f (Ns r.rank r) ((cs r.rank).start r) :=
  calls_sumCo cs f _ r

end Sum

/-! ### The six procedures -/

section Family

/-- **A procedure** `i` of [SW19]: a coroutine, a bound on its requests, and the proof that it
computes the step on the requests of rank `i`. -/
structure ProcCo (O : MembershipOracle) (i : ℕ) where
  /-- The coroutine. -/
  co : GStepCo Req Req Ans
  /-- The bound on the number of requests of one call. -/
  bound : Req → ℕ
  /-- It computes the step on the requests of rank `i`. -/
  computes : ProcComputes O i co bound

/-- The coroutine of the unused indices: no state, answers `sw19Ans₀` (no request has rank
`≥ 6`, `rank_le_five`). -/
def nullCo : GStepCo Req Req Ans where
  σ := Empty
  start _ := .done sw19Ans₀
  resume s _ := s.elim

/-- The family of the six procedures, indexed by rank. -/
def procFamily (c₀ c₁ c₂ c₃ c₄ c₅ : GStepCo Req Req Ans) : ℕ → GStepCo Req Req Ans
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | 4 => c₄
  | 5 => c₅
  | _ + 6 => nullCo

/-- The family of the request bounds, indexed by rank. -/
def boundFamily (N₀ N₁ N₂ N₃ N₄ N₅ : Req → ℕ) : ℕ → Req → ℕ
  | 0 => N₀
  | 1 => N₁
  | 2 => N₂
  | 3 => N₃
  | 4 => N₄
  | 5 => N₅
  | _ + 6 => fun _ => 0

variable {O : MembershipOracle}

/-- Every member of the family computes the step on its requests. -/
theorem procComputes_family (P₀ : ProcCo O 0) (P₁ : ProcCo O 1) (P₂ : ProcCo O 2)
    (P₃ : ProcCo O 3) (P₄ : ProcCo O 4) (P₅ : ProcCo O 5) :
    ∀ i, ProcComputes O i (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co i)
      (boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound i)
  | 0 => P₀.computes
  | 1 => P₁.computes
  | 2 => P₂.computes
  | 3 => P₃.computes
  | 4 => P₄.computes
  | 5 => P₅.computes
  | i + 6 => fun _ r hr => absurd hr (by have := rank_le_five r; omega)

/-- **The one coroutine of [SW19]** from its six procedures. -/
def sw19Co (P₀ : ProcCo O 0) (P₁ : ProcCo O 1) (P₂ : ProcCo O 2) (P₃ : ProcCo O 3)
    (P₄ : ProcCo O 4) (P₅ : ProcCo O 5) : GStepCo Req Req Ans :=
  sumCo (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co)

/-- The request bound of the one coroutine. -/
def sw19CoBound (P₀ : ProcCo O 0) (P₁ : ProcCo O 1) (P₂ : ProcCo O 2) (P₃ : ProcCo O 3)
    (P₄ : ProcCo O 4) (P₅ : ProcCo O 5) (r : Req) : ℕ :=
  boundFamily P₀.bound P₁.bound P₂.bound P₃.bound P₄.bound P₅.bound r.rank r

/-- **The one coroutine computes `sw19Step O`**, so the generic machine computes its fuel
recursion (`GMachine.gMachineRun_eq_fuelRec_of_nodes`), which is `sw19Oracle.run`
(`sw19Oracle_run_eq`) for `O = schreierSimsOracle`. -/
theorem sw19Co_computes (P₀ : ProcCo O 0) (P₁ : ProcCo O 1) (P₂ : ProcCo O 2) (P₃ : ProcCo O 3)
    (P₄ : ProcCo O 4) (P₅ : ProcCo O 5) :
    (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).Computes (sw19Step O) (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) :=
  sumCo_computes _ (procComputes_family P₀ P₁ P₂ P₃ P₄ P₅)

end Family

/-! ### The branch loop of the transitive cases -/

section Branch

/-- **The state of the branch loop**: the request `r = (x, Δρ)` being canonized, its branches `bs`,
the index `i` of the branch whose answer is awaited, and the answers of the branches before it,
most recent first (read with `Ans.get` at the degree of `r`). -/
structure BranchSt where
  /-- The request. -/
  r : Req
  /-- The branches of its allowed labelings. -/
  bs : List (LCoset r.deg)
  /-- The index of the branch whose answer is awaited. -/
  i : ℕ
  /-- The answers so far, most recent first. -/
  accRev : List (LCoset r.deg)

variable (O : MembershipOracle)

/-- **The result of the branch loop**: the merge of the answers of minimal canonical form,
[SW19]'s `⟨Δ₁ρ₁, …, Δ_rρ_r⟩`. -/
def branchFinal (r : Req) (acc : List (LCoset r.deg)) : Ans :=
  ⟨r.deg, merge O (minSel (brKey O r) acc)⟩

/-- **The first transition of the branch loop** on the request `r` with branches `bs`: the
request of the first branch, or the merge of nothing if there is none. -/
def branchStart (r : Req) : List (LCoset r.deg) → GYield BranchSt Req Ans
  | [] => .done (branchFinal O r [])
  | c :: cs => .call (withD r c) ⟨r, c :: cs, 0, []⟩

/-- **Resuming the branch loop** with the answer to branch `i`: the next branch is requested, or
the loop ends with the merge of the answers of minimal canonical form. -/
def branchResume (st : BranchSt) (a : Ans) : GYield BranchSt Req Ans :=
  if h : st.i + 1 < st.bs.length then
    .call (withD st.r st.bs[st.i + 1]) ⟨st.r, st.bs, st.i + 1, a.get st.r.deg :: st.accRev⟩
  else .done (branchFinal O st.r (a.get st.r.deg :: st.accRev).reverse)

/-- The answers of the branches, read at the degree of `r`. -/
def branchAns (f : Req → Ans) (r : Req) (c : LCoset r.deg) : LCoset r.deg :=
  (f (withD r c)).get r.deg

variable {O}

/-- The run of the loop from the request of branch `i`, with the answers of the branches before it
received. -/
theorem run_branch_from (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) :
    ∀ (k i : ℕ) (hi : i < bs.length), bs.length - i = k →
      GYield.run (branchResume O) f k
          (.call (withD r bs[i]) ⟨r, bs, i, ((bs.take i).map (branchAns f r)).reverse⟩) =
        some (branchFinal O r (bs.map (branchAns f r)))
  | 0, i, hi, hk => by omega
  | k + 1, i, hi, hk => by
    rw [GYield.run_succ_call, branchResume]
    dsimp only
    have htake : (bs.take (i + 1)).map (branchAns f r) =
        (bs.take i).map (branchAns f r) ++ [branchAns f r bs[i]] := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]
    by_cases h : i + 1 < bs.length
    · rw [dite_eq_left h]
      have e : (f (withD r bs[i])).get r.deg :: ((bs.take i).map (branchAns f r)).reverse =
          ((bs.take (i + 1)).map (branchAns f r)).reverse := by
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
        rfl
      rw [e]
      exact run_branch_from f r bs k (i + 1) h (by omega)
    · rw [dite_eq_right h]
      have hlen : bs.length = i + 1 := by omega
      have e : ((f (withD r bs[i])).get r.deg :: ((bs.take i).map (branchAns f r)).reverse).reverse =
          bs.map (branchAns f r) := by
        rw [List.reverse_cons, List.reverse_reverse]
        have hfull : bs.take (i + 1) = bs := List.take_of_length_le (by omega)
        have e2 : bs.map (branchAns f r) = (bs.take (i + 1)).map (branchAns f r) := by
          rw [hfull]
        rw [e2, htake]
        rfl
      rw [e, GYield.run_done]

/-- **The run of the branch loop**: with the branches answered by `f`, it returns the merge of the
answers of minimal canonical form, within `|bs|` requests. -/
theorem run_branch (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) :
    GYield.run (branchResume O) f bs.length (branchStart O r bs) =
      some (branchFinal O r (bs.map (branchAns f r))) := by
  cases bs with
  | nil => rw [branchStart, GYield.run_done]; rfl
  | cons c cs =>
    have := run_branch_from (O := O) f r (c :: cs) (c :: cs).length 0 (by simp) (by simp)
    simpa [branchStart] using this

/-- The requests of the loop from branch `i`. -/
theorem calls_branch_from (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) :
    ∀ (k i : ℕ) (hi : i < bs.length), bs.length - i = k →
      GYield.calls (branchResume O) f k
          (.call (withD r bs[i]) ⟨r, bs, i, ((bs.take i).map (branchAns f r)).reverse⟩) =
        (bs.drop i).map (withD r)
  | 0, i, hi, hk => by omega
  | k + 1, i, hi, hk => by
    rw [GYield.calls_succ_call, branchResume, List.drop_eq_getElem_cons hi, List.map_cons]
    congr 1
    dsimp only
    have htake : (bs.take (i + 1)).map (branchAns f r) =
        (bs.take i).map (branchAns f r) ++ [branchAns f r bs[i]] := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]
    by_cases h : i + 1 < bs.length
    · rw [dite_eq_left h]
      have e : (f (withD r bs[i])).get r.deg :: ((bs.take i).map (branchAns f r)).reverse =
          ((bs.take (i + 1)).map (branchAns f r)).reverse := by
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
        rfl
      rw [e]
      exact calls_branch_from f r bs k (i + 1) h (by omega)
    · rw [dite_eq_right h, GYield.calls_done, List.drop_eq_nil_of_le (by omega), List.map_nil]

/-- **The requests of the branch loop**: one per branch, in order, with the instance kept. -/
theorem calls_branch (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) :
    GYield.calls (branchResume O) f bs.length (branchStart O r bs) = bs.map (withD r) := by
  cases bs with
  | nil => rw [branchStart, GYield.calls_done, List.map_nil]
  | cons c cs =>
    have := calls_branch_from (O := O) f r (c :: cs) (c :: cs).length 0 (by simp) (by simp)
    simpa [branchStart] using this

/-- The suspended states of the loop from branch `i`. -/
theorem mem_suspensions_branch_from (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) :
    ∀ (k i : ℕ) (hi : i < bs.length), bs.length - i = k → ∀ p,
      p ∈ GYield.suspensions (branchResume O) f k
          (.call (withD r bs[i]) ⟨r, bs, i, ((bs.take i).map (branchAns f r)).reverse⟩) →
        ∃ (j : ℕ) (hj : j < bs.length), p = (withD r bs[j],
          ⟨r, bs, j, ((bs.take j).map (branchAns f r)).reverse⟩)
  | 0, i, hi, hk, _, _ => by omega
  | k + 1, i, hi, hk, p, hp => by
    rw [GYield.suspensions_succ_call, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨i, hi, rfl⟩
    · rw [branchResume] at hp
      dsimp only at hp
      have htake : (bs.take (i + 1)).map (branchAns f r) =
          (bs.take i).map (branchAns f r) ++ [branchAns f r bs[i]] := by
        rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]
      by_cases h : i + 1 < bs.length
      · rw [dite_eq_left h] at hp
        have e : (f (withD r bs[i])).get r.deg :: ((bs.take i).map (branchAns f r)).reverse =
            ((bs.take (i + 1)).map (branchAns f r)).reverse := by
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
          rfl
        rw [e] at hp
        exact mem_suspensions_branch_from f r bs k (i + 1) h (by omega) p hp
      · rw [dite_eq_right h, GYield.suspensions_done] at hp
        exact absurd hp List.not_mem_nil

/-- **The suspended states of the branch loop**: waiting for the answer to branch `j`, with the
answers of the branches before it. -/
theorem mem_suspensions_branch (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg))
    (p : Req × BranchSt)
    (hp : p ∈ GYield.suspensions (branchResume O) f bs.length (branchStart O r bs)) :
    ∃ (j : ℕ) (hj : j < bs.length),
      p = (withD r bs[j], ⟨r, bs, j, ((bs.take j).map (branchAns f r)).reverse⟩) := by
  cases bs with
  | nil => rw [branchStart, GYield.suspensions_done] at hp; exact absurd hp List.not_mem_nil
  | cons c cs =>
    refine mem_suspensions_branch_from (O := O) f r (c :: cs) (c :: cs).length 0 (by simp)
      (by simp) p ?_
    simpa [branchStart] using hp

end Branch

end ShortestVectorLIP.WordRAM.SW19W
