import SingleExponentialLIP.Cost.Step5Bounds

/-!
# The executed Step 5 transitions at Level F (Lemma 20, Eq. (34))

The bounds of `Cost/Step5Bounds.lean` on the Step 5 transitions of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3, "Spanning stars") take
uniform facts about the frames, tuples, tables and kept cosets of the transitions as hypotheses.
This module derives those that follow from the Level-F results on the executed recursion of
`lipF`:

* `frameFacts_of_facts`: the frame of an executed Step 5 call meets `FrameFacts` at `A = blockA n`
  points, the uniform height `H = shellHt c n n' b₀` of Lemma 20 (`ShellReqFacts`) and
  `T = 2^{32 n}` tuple trials, the last by **Eq. (34)** (`Step5PivotFacts.pow_le`:
  `|X|^k ≤ 2^{32 d}`, with `|Z'| ≤ |X'| = |X|` and `d ≤ D ≤ n`);
* `cosetBd_of_lipAnswerBounds`: the answers of the executed calls (`LipAnswerBounds`,
  `Cost/AnswerHeights.lean`) have rank at most `n`, at most `4^{n+1} + 2 n²` generators and height
  at most `2^22 ((n + n') 2^n)^32 (h + 1)`;
* **`step5_mem_suspensions`**: the suspended states of `step5Co` started on `a` with the requests
  answered by `f` are exactly of two kinds: a level state `level fr ans q rest` with
  `fr = step5CoFrameOf G a`, the comparisons `q :: rest` a suffix of `step5CoTriples G G' fr` and
  `ans` the stored answers of the comparisons before `q`, issuing the shell request of `q`; or a
  state `star fr (step5Table … fr f) Cs (wsT G' fr t) Gw rest` at a cursor `t < |jsF G' fr|`, with
  the table of all stored answers (`step5Table`), the tuples after the cursor, a nonempty named
  gluing `Gw`, at most `t` kept cosets, each the coset `C_{w'}` of an earlier tuple `w'`, issuing
  the star lattice request of the tuple.

The definitions `step5Answers` (the stored answers at the end of the level phase) and
`step5Table` (the table assembled from them) name the data of an executed call. No numbered
statement of the paper is proved here beyond these restatements.
-/

namespace SingleExponentialLIP.WordRAM.Step5Bounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds

variable {n n' : ℕ}

/-! ### The frames of executed Step 5 calls -/

section Frames

variable {SO : ShrunkSubspaceOracle} {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The frame of an executed Step 5 call meets `FrameFacts`** at `A = blockA n`,
`H = shellHt c n n' b₀` and `T = 2^{32 n}`, from the request facts of Lemma 20 (`ShellReqFacts`)
and Eq. (34) (`Step5PivotFacts`). -/
theorem frameFacts_of_facts {b₀ D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h2 : 2 ≤ b₀)
    (hf : ShellReqFacts (LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X ρ X' ρ')
    (hp : Step5PivotFacts (LatticeCoW.hermiteOf O) G D X ρ X') :
    FrameFacts (LatticeCoW.hermiteOf O) G G' (blockA n) (shellHt SO.c n n' b₀) (2 ^ (32 * n))
      (step5CoFrameOf G (D, X, X', ρ, ρ')) := by
  have hX : X.length ≤ blockA n := hf.length_le.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hD1 := hf.one_le
  have hDn := hf.le_left
  have hZ : (Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length ≤ X.length :=
    (List.length_filter_le _ _).trans hp.length_eq.le
  refine ⟨hX, hf.length_le'.trans (LatticeStepBounds.blockA_mono hf.le_left),
    hp.pivots_le.trans hX, fun z hz => (mem_eligibleF.1 ((greedyPivotsF_spec G X ρ).2 z hz)).1,
    h2.trans (le_shellHt (by omega)), hf.htG, hf.htG', hf.htX, hf.htX', hf.htρ, hf.htρ',
    hf.span_length.trans hDn, hf.span_length'.trans hDn, hf.htSpan, hf.htSpan', ?_⟩
  refine max_le ?_ Nat.one_le_two_pow
  calc (Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length.descFactorial
          (greedyPivotsF G X ρ).length
      ≤ (Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length ^
          (greedyPivotsF G X ρ).length := Nat.descFactorial_le_pow _ _
    _ ≤ X.length ^ (greedyPivotsF G X ρ).length := Nat.pow_le_pow_left hZ _
    _ ≤ 2 ^ (32 * (spanBasis (LatticeCoW.hermiteOf O) X).length) := hp.pow_le
    _ ≤ 2 ^ (32 * n) := Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left 32 (hf.span_length.trans hDn))

end Frames

/-! ### The answers of the executed calls -/

/-- **The answers of the executed calls have uniform bounds** (`LipAnswerBounds`, for `n ≥ 1`):
rank at most `n`, at most `4^{n+1} + 2 n²` generators, height at most
`2^22 ((n + n') 2^n)^32 (h + 1)`. -/
theorem cosetBd_of_lipAnswerBounds {N : HNFOracle} {VO : VoronoiOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {h : ℕ} {r : Req n n'} {C : CosetF n n'}
    (hC : LipAnswerBounds N VO G h r C) (hn : 1 ≤ n) :
    CosetBd n (4 ^ (n + 1) + 2 * (n * n)) (2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (h + 1)) C := by
  refine ⟨?_, length_gens_le_of_lipAnswerBounds hC, htCoset_le_of_lipAnswerBounds hC hn⟩
  cases r with
  | lattice B B' =>
    obtain ⟨hBn, -, hd, -⟩ := hC
    omega
  | shell D X ρ X' ρ' =>
    obtain ⟨-, hDn, -, hd, -⟩ := hC
    omega

/-! ### The suspended states of Step 5 -/

section Suspensions

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The stored answers at the end of the level phase** of a Step 5 call with frame `fr`, the
requests answered by `f`: the entries of all level comparisons, most recent first
(`run_step5CoLevels` from no stored answer). -/
def step5Answers (fr : Step5CoFrame n n') (f : Req n n' → Ans n n') : Step5CoAnswers n n' :=
  ((step5CoTriples G G' fr).map fun q =>
    step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse

/-- **The table of the cosets `M_{z,z'}` of the tuple phase** of a Step 5 call with frame `fr`, the
requests answered by `f` (`step5CoMTable` at `step5Answers`). -/
def step5Table (fr : Step5CoFrame n n') (f : Req n n' → Ans n n') : Step5CoTable n n' :=
  step5CoMTable PF MO HO G G' fr (step5Answers G G' fr f)

/-- **The suspensions of the tuple loop**: every suspension `(r, s)` of `step5CoTuples` from the
kept cosets `Cs` on the tuples `rest` is at a tuple `ws` of `rest = pre ++ ws :: rest₀` with a
nonempty named gluing `Gw`, in the state `star fr Mt Cs₀ ws Gw rest₀` issuing the star lattice
request of `ws`; the kept cosets `Cs₀` are those of `Cs` and the cosets `C_{w'}` of tuples `w'` of
`pre`, at most `|Cs| + |pre|` of them. -/
theorem step5_mem_suspensions_tuples (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') :
    ∀ (rest : List (List (Vec n'))) (Cs : List (CosetF n n')) (k : ℕ) (r : Req n n')
      (s : Step5CoState n n'),
      (r, s) ∈ Yield.suspensions (step5CoResume PF MO HO G G') f k
        (step5CoTuples PF MO HO G G' fr Mt Cs rest) →
      ∃ pre ws rest₀ Gw Cs₀, rest = pre ++ ws :: rest₀ ∧ s = .star fr Mt Cs₀ ws Gw rest₀ ∧
        step5CoGlue PF MO HO G G' fr Mt ws = some Gw ∧ r = step5CoLatticeReq HO G G' fr ws ∧
        Cs₀.length ≤ Cs.length + pre.length ∧
        ∀ C ∈ Cs₀, C ∈ Cs ∨ ∃ ws' ∈ pre, ∃ Gw', step5CoGlue PF MO HO G G' fr Mt ws' = some Gw' ∧
          step5CoTupleCoset PF HO G G' fr ws' Gw' (f (step5CoLatticeReq HO G G' fr ws')) = some C
  | [], Cs, k, r, s, h => by
    rw [step5CoTuples_nil, Yield.suspensions_done] at h
    exact absurd h List.not_mem_nil
  | ws :: rest, Cs, k, r, s, h => by
    rcases hg : step5CoGlue PF MO HO G G' fr Mt ws with _ | Gw
    · rw [step5CoTuples_cons_of_eq_none PF MO HO G G' fr Mt Cs ws rest hg] at h
      obtain ⟨pre, ws₁, rest₀, Gw₁, Cs₀, e, hs, hg₁, hr, hlen, hC⟩ :=
        step5_mem_suspensions_tuples f fr Mt rest Cs k r s h
      refine ⟨ws :: pre, ws₁, rest₀, Gw₁, Cs₀, by rw [e]; rfl, hs, hg₁, hr, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · intro C hCm
        rcases hC C hCm with h₁ | ⟨ws', hws', Gw', h₁, h₂⟩
        · exact Or.inl h₁
        · exact Or.inr ⟨ws', List.mem_cons_of_mem _ hws', Gw', h₁, h₂⟩
    · rw [step5CoTuples_cons_of_eq_some PF MO HO G G' fr Mt Cs ws rest hg] at h
      cases k with
      | zero =>
        rw [Yield.suspensions_zero_call] at h
        exact absurd h List.not_mem_nil
      | succ k =>
        rw [Yield.suspensions_succ_call, step5CoResume_star] at h
        rcases List.mem_cons.1 h with h₀ | h₀
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
          exact ⟨[], ws, rest, Gw, Cs, rfl, rfl, hg, rfl, by simp, fun C hC => Or.inl hC⟩
        · obtain ⟨pre, ws₁, rest₀, Gw₁, Cs₀, e, hs, hg₁, hr, hlen, hC⟩ :=
            step5_mem_suspensions_tuples f fr Mt rest _ k r s h₀
          have hpush : (step5CoPush (step5CoTupleCoset PF HO G G' fr ws Gw
              (f (step5CoLatticeReq HO G G' fr ws))) Cs).length ≤ Cs.length + 1 := by
            cases step5CoTupleCoset PF HO G G' fr ws Gw (f (step5CoLatticeReq HO G G' fr ws)) <;>
              simp [step5CoPush]
          refine ⟨ws :: pre, ws₁, rest₀, Gw₁, Cs₀, by rw [e]; rfl, hs, hg₁, hr, ?_, ?_⟩
          · rw [List.length_cons]
            omega
          · intro C hCm
            rcases hC C hCm with h₁ | ⟨ws', hws', Gw', h₁, h₂⟩
            · rcases hcw : step5CoTupleCoset PF HO G G' fr ws Gw
                  (f (step5CoLatticeReq HO G G' fr ws)) with _ | Cw
              · rw [hcw] at h₁
                simp only [step5CoPush] at h₁
                exact Or.inl h₁
              · rw [hcw] at h₁
                simp only [step5CoPush] at h₁
                rcases List.mem_cons.1 h₁ with rfl | h₁
                · exact Or.inr ⟨ws, List.mem_cons_self, Gw, hg, hcw⟩
                · exact Or.inl h₁
            · exact Or.inr ⟨ws', List.mem_cons_of_mem _ hws', Gw', h₁, h₂⟩

/-- **The suspensions of the level loop**: run from the stored answers `ans` on the comparisons
`rest` with at least `|rest|` requests answered, every suspension is either at a comparison `q` of
`rest = pre ++ q :: rest₀`, in the state `level fr ans' q rest₀` with the answers of `pre` stored
in front of `ans`, issuing the shell request of `q`, or a suspension of the tuple loop on all
candidate tuples with the table of all stored answers. -/
theorem step5_mem_suspensions_levels (f : Req n n' → Ans n n') (fr : Step5CoFrame n n') :
    ∀ (rest : List (ℕ × Vec n' × ℚ)) (ans : Step5CoAnswers n n') (k : ℕ) (r : Req n n')
      (s : Step5CoState n n'),
      (r, s) ∈ Yield.suspensions (step5CoResume PF MO HO G G') f (rest.length + k)
        (step5CoLevels PF MO HO G G' fr ans rest) →
      (∃ pre q rest₀, rest = pre ++ q :: rest₀ ∧
          s = .level fr ((pre.map fun q =>
            step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse ++ ans) q rest₀ ∧
          r = step5CoShellReq G G' fr q) ∨
        (r, s) ∈ Yield.suspensions (step5CoResume PF MO HO G G') f k
          (step5CoTuples PF MO HO G G' fr (step5CoMTable PF MO HO G G' fr
            ((rest.map fun q => step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse ++
              ans)) [] (step5CoCandidates G' fr))
  | [], ans, k, r, s, h => by
    rw [List.length_nil, Nat.zero_add, step5CoLevels_nil] at h
    exact Or.inr h
  | q :: rest, ans, k, r, s, h => by
    rw [List.length_cons, show rest.length + 1 + k = (rest.length + k) + 1 by omega,
      step5CoLevels_cons, Yield.suspensions_succ_call, step5CoResume_level] at h
    rcases List.mem_cons.1 h with h₀ | h₀
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
      exact Or.inl ⟨[], q, rest, rfl, rfl, rfl⟩
    · rcases step5_mem_suspensions_levels f fr rest _ k r s h₀ with ⟨pre, q₀, rest₀, e, hs, hr⟩ | h₁
      · refine Or.inl ⟨q :: pre, q₀, rest₀, by rw [e]; rfl, ?_, hr⟩
        rw [hs, List.map_cons, List.reverse_cons, List.append_assoc]
        rfl
      · refine Or.inr ?_
        rw [List.map_cons, List.reverse_cons, List.append_assoc]
        exact h₁

/-- The tuple of the cursor `t` among the candidate tuples is `wsT G' fr t`. -/
theorem step5_getElem_map_wsOf_jsF (fr : Step5CoFrame n n') {t : ℕ}
    (ht : t < ((Step5TuplesW.jsF G' fr).map (Step5TuplesW.wsOf G' fr)).length) :
    ((Step5TuplesW.jsF G' fr).map (Step5TuplesW.wsOf G' fr))[t] =
      Step5TuplesW.TupStepW.wsT G' fr t := by
  have ht' : t < (Step5TuplesW.jsF G' fr).length := by simpa using ht
  have h := Step5TuplesW.drop_jsF_eq G' fr ht'
  rw [List.drop_eq_getElem_cons ht', List.map_cons] at h
  rw [List.getElem_map]
  exact (List.cons.inj h).1

/-- **The suspended states of Step 5** (`step5Co` started on `a`, the requests answered by `f`,
within its budget `step5CoFuel`): with `fr = step5CoFrameOf G a`, either

* a level state `level fr ans q rest` with `step5CoTriples G G' fr = pre ++ q :: rest`, the stored
  answers `ans` of the comparisons of `pre` (most recent first), issuing the shell request of `q`;
  or
* a state `star fr (step5Table … fr f) Cs (wsT G' fr t) Gw rest` at a cursor `t < |jsF G' fr|`,
  with the tuples after the cursor, a nonempty named gluing `Gw` of the tuple, at most `t` kept
  cosets, each the coset `C_{w'}` of the tuple of a cursor `t' < t` (with its answer `f` and a
  nonempty named gluing), issuing the star lattice request of the tuple. -/
theorem step5_mem_suspensions (f : Req n n' → Ans n n') (a : Step5CoArgs n n') {r : Req n n'}
    {s : Step5CoState n n'}
    (h : (r, s) ∈ Yield.suspensions (step5Co PF MO HO G G').resume f (step5CoFuel G G' a)
      ((step5Co PF MO HO G G').start a)) :
    (∃ pre q rest, step5CoTriples G G' (step5CoFrameOf G a) = pre ++ q :: rest ∧
        s = .level (step5CoFrameOf G a) ((pre.map fun q => step5CoEntry G G' (step5CoFrameOf G a)
          q (f (step5CoShellReq G G' (step5CoFrameOf G a) q))).reverse) q rest ∧
        r = step5CoShellReq G G' (step5CoFrameOf G a) q) ∨
      ∃ t, t < (Step5TuplesW.jsF G' (step5CoFrameOf G a)).length ∧ ∃ Cs Gw,
        s = .star (step5CoFrameOf G a) (step5Table PF MO HO G G' (step5CoFrameOf G a) f) Cs
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t) Gw
          (((Step5TuplesW.jsF G' (step5CoFrameOf G a)).drop (t + 1)).map
            (Step5TuplesW.wsOf G' (step5CoFrameOf G a))) ∧
        step5CoGlue PF MO HO G G' (step5CoFrameOf G a)
          (step5Table PF MO HO G G' (step5CoFrameOf G a) f)
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t) = some Gw ∧
        r = step5CoLatticeReq HO G G' (step5CoFrameOf G a)
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t) ∧
        Cs.length ≤ t ∧
        ∀ C ∈ Cs, ∃ t' < t, ∃ Gw', step5CoGlue PF MO HO G G' (step5CoFrameOf G a)
            (step5Table PF MO HO G G' (step5CoFrameOf G a) f)
            (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t') = some Gw' ∧
          step5CoTupleCoset PF HO G G' (step5CoFrameOf G a)
            (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t') Gw'
            (f (step5CoLatticeReq HO G G' (step5CoFrameOf G a)
              (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t'))) = some C := by
  set fr := step5CoFrameOf G a with hfr
  change (r, s) ∈ Yield.suspensions (step5CoResume PF MO HO G G') f (step5CoFuel G G' a)
    (step5CoLevels PF MO HO G G' fr [] (step5CoTriples G G' fr)) at h
  rw [step5CoFuel_eq] at h
  rcases step5_mem_suspensions_levels PF MO HO G G' f fr _ [] _ r s h with
    ⟨pre, q, rest, e, hs, hr⟩ | h₁
  · exact Or.inl ⟨pre, q, rest, e, by rw [hs, List.append_nil], hr⟩
  right
  rw [List.append_nil] at h₁
  change (r, s) ∈ Yield.suspensions (step5CoResume PF MO HO G G') f _
    (step5CoTuples PF MO HO G G' fr (step5Table PF MO HO G G' fr f) [] (step5CoCandidates G' fr))
    at h₁
  obtain ⟨pre, ws, rest₀, Gw, Cs₀, e, hs, hg, hr, hlen, hC⟩ :=
    step5_mem_suspensions_tuples PF MO HO G G' f fr _ _ [] _ r s h₁
  rw [Step5TuplesW.step5CoCandidates_eq] at e
  have hlenJ := congrArg List.length e
  rw [List.length_map, List.length_append, List.length_cons] at hlenJ
  have ht : pre.length < (Step5TuplesW.jsF G' fr).length := by omega
  have hdrop : ((Step5TuplesW.jsF G' fr).drop pre.length).map (Step5TuplesW.wsOf G' fr) =
      ws :: rest₀ := by
    rw [List.map_drop, e, List.drop_left]
  rw [Step5TuplesW.drop_jsF_eq G' fr ht] at hdrop
  obtain ⟨hws, hrest⟩ := List.cons.inj hdrop
  have hws' : ws = Step5TuplesW.TupStepW.wsT G' fr pre.length := hws.symm
  subst hws'
  refine ⟨pre.length, ht, Cs₀, Gw, by rw [hs, ← hrest], hg, hr, by simpa using hlen, ?_⟩
  intro C hCm
  rcases hC C hCm with h₁ | ⟨ws', hws'm, Gw', h₂, h₃⟩
  · exact absurd h₁ List.not_mem_nil
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hws'm
  have hi' : i < ((Step5TuplesW.jsF G' fr).map (Step5TuplesW.wsOf G' fr)).length := by
    rw [List.length_map]
    omega
  have hget : pre[i] = Step5TuplesW.TupStepW.wsT G' fr i := by
    rw [← step5_getElem_map_wsOf_jsF G' fr hi']
    simp only [e]
    rw [List.getElem_append_left hi]
  rw [hget] at h₂ h₃
  exact ⟨i, hi, Gw', h₂, h₃⟩

end Suspensions

end SingleExponentialLIP.WordRAM.Step5Bounds
