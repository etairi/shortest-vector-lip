import ShortestVectorLIP.WordRAM.SW19.CoObjW4

/-!
# [SW19, Theorem 17] on the word RAM: the costs of the transitions of CL_Object (M9, W6)

Closed forms of the instruction-and-cell bounds of `objTrans sf` (`WordRAM/SW19/CoObjW4.lean`), for
stage W7. Reading an answer at the degree `N` costs `getCost N = 6 N + 45`; the start costs `60`; a
resumption costs `6 N + 85` (`final`), `6 N + 110` (`iterInt`, `iterSet`), and
`6 N + 115` for an entry that is not the last; after the last entry, `11 |Λs| + 42` more for the
array of the answers and the first request (`Λs` the answers, `|Λs| = |entries X|`), plus the bound
`sf.time l Λs D` of the set-final program for a set `X = .set l`. All bounds are linear in `N`
and in the number of entries, which are at most the tree size of the object. It proves no numbered
statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

namespace ObjCost

variable {O : MembershipOracle} (sf : ObjSetFin O)

/-- Reading an answer at the degree `N`: `6 N + 45`. -/
theorem getCost_eq (N : ℕ) : ObjW.getCost N = 6 * N + 45 := by
  unfold ObjW.getCost AnsGetW.time AnsGetW.alloc MergeNilW.time MergeNilW.alloc PermOne.time
  omega

theorem getCost_mono {N N' : ℕ} (h : N ≤ N') : ObjW.getCost N ≤ ObjW.getCost N' := by
  rw [getCost_eq, getCost_eq]; omega

/-- The start: `60`. -/
theorem startTime_eq (w : ℕ) (q : Req) : (objTrans sf).startTime w q = 60 :=
  rfl

/-- The resumption of `final N`. -/
theorem resumeTime_final (w N : ℕ) (a : Ans) :
    (objTrans sf).resumeTime w (.final N) a = 6 * N + 85 := by
  show ObjFinalW.time N + 20 = _
  unfold ObjFinalW.time; rw [getCost_eq]

/-- The resumption of `iterInt N rest`. -/
theorem resumeTime_iterInt (w N : ℕ) (rest : List (LCoset N)) (a : Ans) :
    (objTrans sf).resumeTime w (.iterInt N rest) a = 6 * N + 110 := by
  show ObjIterW.time N + 20 = _
  unfold ObjIterW.time; rw [getCost_eq]

/-- The resumption of `iterSet N rest`. -/
theorem resumeTime_iterSet (w N : ℕ) (rest : List (SetInst N)) (a : Ans) :
    (objTrans sf).resumeTime w (.iterSet N rest) a = 6 * N + 110 := by
  show ObjIterW.time N + 20 = _
  unfold ObjIterW.time; rw [getCost_eq]

/-- The resumption of `ent N X D i acc`: `6 N + 115`, plus `11 (|acc| + 1) + 42` and the set-final
bound after the last entry. -/
theorem resumeTime_ent (w N : ℕ) (X : HFObj N) (D : LCoset N) (i : ℕ) (acc : List (LCoset N))
    (a : Ans) :
    (objTrans sf).resumeTime w (.ent N X D i acc) a =
      6 * N + 115 + if i + 1 < (objEntries X).length then 0 else
        11 * (acc.length + 1) + 42 + ObjFinW.setPart sf X (a.get N :: acc).reverse D := by
  show ObjEntW.time sf X D i acc a + 20 = _
  unfold ObjEntW.time ObjFinW.time ObjFinW.revTime
  rw [getCost_eq]
  split_ifs
  · omega
  · simp only [List.length_reverse, List.length_cons]; omega

/-- **A uniform bound on the resumptions of `ent`**: `6 N + 11 (|acc| + 1) + 157` plus the
set-final bound. -/
theorem resumeTime_ent_le (w N : ℕ) (X : HFObj N) (D : LCoset N) (i : ℕ)
    (acc : List (LCoset N)) (a : Ans) :
    (objTrans sf).resumeTime w (.ent N X D i acc) a ≤
      6 * N + 11 * (acc.length + 1) + 157 + ObjFinW.setPart sf X (a.get N :: acc).reverse D := by
  rw [resumeTime_ent]
  split_ifs <;> omega

end ObjCost

end ShortestVectorLIP.WordRAM.SW19W
