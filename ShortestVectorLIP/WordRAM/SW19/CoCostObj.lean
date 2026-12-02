import ShortestVectorLIP.WordRAM.SW19.CoCostProcs
import ShortestVectorLIP.WordRAM.SW19.CoObjCost

/-!
# [SW19, Theorem 17] on the word RAM: the cost facts of CL_Object (M9, W7)

The calls fact `CostCallsOK` and the cost fact `CostProcOK` (`WordRAM/SW19/CoCostBound.lean`) for
CL_Object (`objTrans sf`, `WordRAM/SW19/CoObjW4.lean`). Its transitions are linear in the degree
and the number of entries (`WordRAM/SW19/CoObjCost.lean`), except the set-final program `sf` run
after the last entry of a set. The cost fact is therefore parametric in a cost fact `CostSetFinOK sf`
for `sf`: one cost shape on `sf.time l Λs D` for sets `l` of tree size at most `s`, allowed cosets
and answers `Λs` (one per entry) with at most `sizeGens N s` generators. The answers to the entries
satisfy this by F8 (`SizeOK.answer_gens_le`, `GensOK`). It proves no numbered statement of [SW19]
or of the paper.

## Main results

* `cost_deg_of_mem_sw19Calls_obj`: the requests of CL_Object have the degree `N`.
* `CostSetFinOK sf`: the cost fact of the set-final program (to be supplied with `sf`).
* `costCallsOK_obj`; **`costProcOK_obj`** (from `CostSetFinOK sf`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

variable {O : MembershipOracle}

/-- The requests of CL_Object at `(X, Δρ)` over `Fin N` have the degree `N`. -/
theorem cost_deg_of_mem_sw19Calls_obj {f : Req → Ans} {N : ℕ} {X : HFObj N} {D : LCoset N}
    {t : Req} (ht : t ∈ sw19Calls O f (.obj N X D)) : t.deg = N := by
  simp only [sw19Calls, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ <;> rfl

/-- A linear bound in a quantity of at most the size is shaped. -/
theorem cost_lin_le (a b : ℕ) {N s x : ℕ} (h : x ≤ s) : a * x + b ≤ costShape (a + b) 1 N s := by
  unfold costShape
  have h1 : a * x + b ≤ (a + b) * (s + 1) := by nlinarith
  have h2 : s + 1 ≤ 2 ^ (1 * N) * (s + 1) ^ 1 := by
    rw [pow_one]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- **The cost fact of the set-final program** `sf` of CL_Object: one cost shape on
`sf.time l Λs D` for a set `l` of tree size at most `s` (with `N ≤ s`), an allowed coset `D` and
answers `Λs`, one per entry, with at most `sizeGens N s` generators each. -/
def CostSetFinOK (sf : ObjSetFin O) : Prop :=
  ∃ A e, ∀ (N s : ℕ) (l : List (HFObj N)) (Λs : List (LCoset N)) (D : LCoset N), N ≤ s →
    Keys.objSize (HFObj.set l) ≤ s → D.2.length ≤ sizeGens N s → Λs.length = l.length →
    (∀ Λ ∈ Λs, Λ.2.length ≤ sizeGens N s) → sf.time l Λs D ≤ costShape A e N s

/-- **The calls of CL_Object** are the exact requests. -/
theorem costCallsOK_obj : CostCallsOK O 5 (objProc O).co (objProc O).bound := by
  intro f r hr
  cases r with
  | obj N X D => exact calls_objCo_eq_sw19Calls f N X D
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr

/-- The start bound of CL_Object (a constant). -/
theorem cost_obj_start (sf : ObjSetFin O) : CostStartOK (objTrans sf) 60 0 :=
  fun w N s r _ _ _ => (ObjCost.startTime_eq sf w r).trans_le (le_costShape_const 60 N s)

/-- The bound after the last entry of a set: the set-final program. -/
theorem cost_obj_setPart_le (sf : ObjSetFin O) {Asf esf : ℕ}
    (hsf : ∀ (N s : ℕ) (l : List (HFObj N)) (Λs : List (LCoset N)) (D : LCoset N), N ≤ s →
      Keys.objSize (HFObj.set l) ≤ s → D.2.length ≤ sizeGens N s → Λs.length = l.length →
      (∀ Λ ∈ Λs, Λ.2.length ≤ sizeGens N s) → sf.time l Λs D ≤ costShape Asf esf N s)
    {N s : ℕ} (hN : N ≤ s) (X : HFObj N) (hX : Keys.objSize X ≤ s) (D : LCoset N)
    (hD : D.2.length ≤ sizeGens N s) (Λs : List (LCoset N))
    (hlen : Λs.length = (objEntries X).length) (hΛ : ∀ Λ ∈ Λs, Λ.2.length ≤ sizeGens N s) :
    ObjFinW.setPart sf X Λs D ≤ costShape Asf esf N s := by
  cases X with
  | vertex v => exact Nat.zero_le _
  | coset ρ S => exact Nat.zero_le _
  | tuple l => exact Nat.zero_le _
  | set l => exact hsf N s l Λs D hN hX hD hlen hΛ

/-- The resume bound of CL_Object, from the cost fact of `sf`. -/
theorem cost_obj_resume (sf : ObjSetFin O) (hsf : CostSetFinOK sf) :
    ∃ A e, CostResumeOK O (objProc O).bound (objTrans sf) A e := by
  obtain ⟨Asf, esf, hsf⟩ := hsf
  refine ⟨200 + Asf, max 1 esf, fun w N s f r r' st hr hN hs hg he hc hp => ?_⟩
  cases r with
  | obj M X D =>
    obtain ⟨hM, hX, hD⟩ := hs.obj_le
    subst hM
    have hMs : M ≤ s := hN
    rcases mem_suspensions_objCo f M X D (r', st) hp with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ |
      ⟨j, hj, h⟩
    · dsimp only at h
      subst h
      rw [ObjCost.resumeTime_final]
      exact costShape_le_of_le (cost_lin_le 6 85 hMs) (by omega) (le_max_left _ _)
    · dsimp only at h
      subst h
      rw [ObjCost.resumeTime_ent]
      have hlenE := length_objEntries_lt X
      have hacc : (((objEntries X).take j).map fun Y => objFn f M Y D).reverse.length = j := by
        rw [List.length_reverse, List.length_map, List.length_take]
        omega
      split_ifs with hlast
      · exact costShape_le_of_le (cost_lin_le 6 115 hMs) (by omega) (le_max_left _ _)
      · -- after the last entry: the answers, one per entry, then the set-final program
        have hcall := cost_mem_calls_of_mem_suspensions hp
        rw [he] at hcall
        have hdeg := cost_deg_of_mem_sw19Calls_obj hcall
        have hans : ((f r').get M).2.length ≤ sizeGens M s := by
          have := (hc r' (he ▸ hcall)).answer_gens_le (hg r')
          rwa [hdeg] at this
        have hΛ : ∀ Λ ∈ ((f r').get M ::
            (((objEntries X).take j).map fun Y => objFn f M Y D).reverse).reverse,
            Λ.2.length ≤ sizeGens M s := by
          intro Λ hΛ
          rw [List.mem_reverse, List.mem_cons] at hΛ
          rcases hΛ with rfl | hΛ
          · exact hans
          · rw [List.mem_reverse] at hΛ
            obtain ⟨Y, -, rfl⟩ := List.mem_map.1 hΛ
            exact (hg (.obj M Y D)).trans (max_le hD (sq_le_sizeGens M s))
        have hlen : ((f r').get M ::
            (((objEntries X).take j).map fun Y => objFn f M Y D).reverse).reverse.length =
              (objEntries X).length := by
          rw [List.length_reverse, List.length_cons, hacc]
          omega
        have hset := cost_obj_setPart_le sf hsf hN X hX D hD _ hlen hΛ
        have hlin : 6 * M + 115 + (11 * (j + 1) + 42) ≤ 17 * s + 168 := by omega
        rw [hacc]
        have h1 := (show 6 * M + 115 + (11 * (j + 1) + 42) ≤ costShape (17 + 168) 1 M s from
          hlin.trans (cost_lin_le 17 168 (le_refl s)))
        have h2 := costShape_add_le h1 hset
        refine le_trans ?_ (costShape_le_of_le h2 (by omega) (by omega))
        omega
    · dsimp only at h
      subst h
      rw [ObjCost.resumeTime_iterInt]
      exact costShape_le_of_le (cost_lin_le 6 110 hMs) (by omega) (le_max_left _ _)
    · dsimp only at h
      subst h
      rw [ObjCost.resumeTime_iterSet]
      exact costShape_le_of_le (cost_lin_le 6 110 hMs) (by omega) (le_max_left _ _)
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr

/-- **The cost fact of CL_Object**, from the cost fact of its set-final program `sf`: linear in the
degree and the tree size of the object, plus the set-final program. -/
theorem costProcOK_obj (sf : ObjSetFin O) (hsf : CostSetFinOK sf) :
    CostProcOK O (objProc O).bound (objTrans sf) :=
  CostProcOK.of ⟨60, 0, cost_obj_start sf⟩ (cost_obj_resume sf hsf)

end ShortestVectorLIP.WordRAM.SW19W
