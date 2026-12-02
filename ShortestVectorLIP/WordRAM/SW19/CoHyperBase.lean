import ShortestVectorLIP.WordRAM.SW19.CoHyperIntrans

/-!
# [SW19, Lemma 12] on the word RAM: the base case of the first transition (M9, W4)

The base case `|A| ≤ 1` of `hyperStart O`: the chain of the cosets `hyperBaseList (liftLabel O) x`
(`Δ₁ρ₁, Label(S₁)↑V, …`, the hyperedges with `S ∩ A = ∅` first) built back to front by two
passes over the hyperedges from the last to the first (first those with `S ∩ A ≠ ∅`, then those
with `S ∩ A = ∅`; per hyperedge `HyperSplitW` for the test and `LiftLabelW` for `Label(S)↑V`), then
the request of CL_Int on the first coset and the frame `[3, 1, N, →next, 2|K| - 1]`. It proves no
numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

/-! ### Level F: the cosets of the base case, back to front -/

section LevelF

variable {N : ℕ}

/-- The two cosets of one hyperedge: `Δρ`, `Label(S)↑V`. -/
abbrev hyperBaseG (O : MembershipOracle) (p : LCoset N × Finset (Fin N)) : List (LCoset N) :=
  [p.1, liftLabel O p.2]

/-- **The cosets of the last `i` hyperedges** whose test `S ∩ A = ∅` has the value `b`. -/
def hyperBasePart (O : MembershipOracle) (A : Finset (Fin N))
    (K : List (LCoset N × Finset (Fin N))) (b : Bool) (i : ℕ) : List (LCoset N) :=
  ((K.drop (K.length - i)).filter fun p => decide (decide (p.2 ∩ A = ∅) = b)).flatMap
    (hyperBaseG O)

theorem hyperBasePart_zero (O : MembershipOracle) (A : Finset (Fin N))
    (K : List (LCoset N × Finset (Fin N))) (b : Bool) : hyperBasePart O A K b 0 = [] := by
  simp [hyperBasePart]

/-- One more hyperedge, from the back. -/
theorem hyperBasePart_succ (O : MembershipOracle) (A : Finset (Fin N))
    (K : List (LCoset N × Finset (Fin N))) (b : Bool) {i : ℕ} (hi : i < K.length) :
    hyperBasePart O A K b (i + 1) =
      (if decide (K[K.length - 1 - i].2 ∩ A = ∅) = b then hyperBaseG O K[K.length - 1 - i]
        else []) ++ hyperBasePart O A K b i := by
  unfold hyperBasePart
  rw [show K.length - (i + 1) = K.length - 1 - i by omega,
    List.drop_eq_getElem_cons (show K.length - 1 - i < K.length by omega),
    show K.length - 1 - i + 1 = K.length - i by omega, List.filter_cons]
  by_cases h : decide (K[K.length - 1 - i].2 ∩ A = ∅) = b
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp [h]

/-- **The cosets of the base case** are the two passes. -/
theorem hyperBaseList_eq_parts (O : MembershipOracle) (x : HyperInst N) :
    hyperBaseList (liftLabel O) x =
      hyperBasePart O x.A x.K true x.K.length ++ hyperBasePart O x.A x.K false x.K.length := by
  have h1 : (x.K.filter fun p => decide (p.2 ∩ x.A = ∅)) =
      x.K.filter fun p => decide (decide (p.2 ∩ x.A = ∅) = true) :=
    List.filter_congr fun p _ => by simp
  have h2 : (x.K.filter fun p => !decide (p.2 ∩ x.A = ∅)) =
      x.K.filter fun p => decide (decide (p.2 ∩ x.A = ∅) = false) :=
    List.filter_congr fun p _ => by simp
  unfold hyperBaseList hyperBasePart
  rw [Nat.sub_self, List.drop_zero, List.flatMap_append, h1, h2]

/-- The number of cosets of the base case. -/
theorem length_hyperBaseList_eq (O : MembershipOracle) (x : HyperInst N) :
    (hyperBaseList (liftLabel O) x).length = 2 * x.K.length :=
  length_hyperBaseList x

end LevelF

variable {O : MembershipOracle}

/-! ### The programs -/

section Program

variable (C : MembershipCode O)

/-- `LiftLabelW` in the bank. -/
def liftCode : Code .standard (7 + (41 + bkH C)) := (LiftLabelW.program C).rename (bll C)

/-- **The test of hyperedge `t - 1 - k`**: its cells, `S ∩ A = ∅` (`HyperSplitW`). -/
def testCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← rtK - rone; rt ← rt - rk; rp1 ← rt + rt; rp1 ← rK + rp1;
  rt ← rp1 + rtwo; ru ← *rt; rt ← rp1 + rone; rv ← *rt;
  xPx ← ru; xPy ← rA; xFr ← coFr; ⟪splitCode C⟫; coFr ← xFr; rcnt ← xC1;
  if rcnt = rzero then [ rp2 ← rone ] else [ rp2 ← rzero ] ]

/-- **Push one hyperedge**: `Label(S)↑V` (`LiftLabelW`), the cells `[→Label, →chain]` and
`[→Δρ, →…]`. -/
def pushCode : Code .standard (7 + (41 + bkH C)) := ram[
  lPs ← ru; lBeta ← coBeta; lHalf ← coHalf; lFr ← coFr; ⟪liftCode C⟫; rnode ← lRes; coFr ← lFr;
  rt ← coFr; *rt ← rnode; rp3 ← rt + rone; *rp3 ← rch; rch ← rt;
  rt ← rp3 + rone; *rt ← rv; rp3 ← rt + rone; *rp3 ← rch; rch ← rt;
  rt ← rp3 + rone; coFr ← rt ]

/-- One hyperedge of a pass. -/
def baseBody : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪testCode C⟫; if rp2 = rwant then [ ⟪pushCode C⟫ ] else [ rp3 ← rp3 ]; rk ← rk + rone ]

/-- One pass over the hyperedges, from the last to the first. -/
def baseLoop : Code .standard (7 + (41 + bkH C)) := .loop (.lt rk rtK) (baseBody C)

/-- **The base case**: the two passes, the request of CL_Int on the first coset, the frame
`[3, 1, N, →next, 2t - 1]`, the call record. -/
def baseCode : Code .standard (7 + (41 + bkH C)) := ram[
  rch ← rzero; rwant ← rzero; rk ← #0; ⟪baseLoop C⟫; rwant ← rone; rk ← #0; ⟪baseLoop C⟫;
  ru ← *rch; rnx ← rch + rone; rnx ← *rnx;
  rq ← coFr; *rq ← rtwo; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← ru; rt ← rt + rone;
  *rt ← rD;
  rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rone; rt ← rt + rone; *rt ← rN;
  rt ← rt + rone; *rt ← rnx; rt ← rt + rone; rlen ← rtK + rtK; rlen ← rlen - rone; *rt ← rlen;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of one hyperedge. -/
def baseStepTime (N : ℕ) : ℕ := HyperSplitW.time N + LiftLabelW.time C N + 60

/-- The cells of one hyperedge. -/
def baseStepAlloc (N : ℕ) : ℕ := HyperSplitW.alloc N + LiftLabelW.alloc C N + 4

/-- The instruction bound of the base case (`t = |K|`). -/
def baseTime (N t : ℕ) : ℕ := 2 * (t * (baseStepTime C N + 2) + 2) + 50

/-- The cells of the base case. -/
def baseAlloc (N t : ℕ) : ℕ := 2 * (t * baseStepAlloc C N) + 12

end Costs

/-! ### The segments -/

section Segments

variable (C : MembershipCode O)

/-- The registers kept by one hyperedge. -/
abbrev baseKeep (r : Fin (7 + (41 + bkH C))) : Prop :=
  r.val < 5 ∨ (7 ≤ r.val ∧ r.val < 12) ∨ (14 ≤ r.val ∧ r.val < 20) ∨ r.val = 40

/-- The registers kept by the test. -/
abbrev testKeep (r : Fin (7 + (41 + bkH C))) : Prop :=
  baseKeep C r ∨ r.val = 29 ∨ r.val = 31 ∨ r.val = 46

/-- The registers kept by the push. -/
abbrev pushKeep (r : Fin (7 + (41 + bkH C))) : Prop :=
  baseKeep C r ∨ r.val = 31 ∨ r.val = 13 ∨ r.val = 39 ∨ r.val = 45

set_option maxHeartbeats 8000000 in
/-- **The test of hyperedge `e = t - 1 - k`**: its coset and its set, and the flag of
`S ∩ A = ∅`. -/
theorem test_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f Pk Pa N k : ℕ} {A : Finset (Fin N)}
    {K : List (LCoset N × Finset (Fin N))} (hk : k < K.length) (hf : x.regs coFr = f)
    (hrK : x.regs rK = Pk) (hrA : x.regs rA = Pa) (htK : x.regs rtK = K.length)
    (hrk : x.regs rk = k) (hone : x.regs rone = 1) (htwo : x.regs rtwo = 2)
    (hzero : x.regs rzero = 0) (hK : HyperListAt w x.mem Pk K f) (hA : VSetAt w x.mem Pa A f)
    (hfit : Fits w (f + HyperSplitW.alloc N)) :
    ∃ y, ExecWithin w (testCode C) x y (HyperSplitW.time N + 30) ∧
      VSetAt w y.mem (y.regs ru) K[K.length - 1 - k].2 (y.regs coFr) ∧
      LCosetAt w y.mem (y.regs rv) K[K.length - 1 - k].1 (y.regs coFr) ∧
      y.regs rp2 = (if K[K.length - 1 - k].2 ∩ A = ∅ then 1 else 0) ∧
      y.regs coFr = f + HyperSplitW.alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), testKeep C r → y.regs r = x.regs r := by
  set e := K.length - 1 - k with he
  have hel : e < K.length := by omega
  have hKf := hK.1
  obtain ⟨hTe, hSe⟩ := hK.2.2 e hel
  obtain ⟨Sp, hSp⟩ : ∃ v, x.mem (Pk + 2 + 2 * e) = v := ⟨_, rfl⟩
  obtain ⟨Tp, hTp⟩ : ∃ v, x.mem (Pk + 1 + 2 * e) = v := ⟨_, rfl⟩
  rw [hSp] at hSe
  rw [hTp] at hTe
  have hSp' : x.mem (Pk + (K.length - 1 - k + (K.length - 1 - k)) + 2) = Sp := by
    rw [← hSp]; congr 1; omega
  have hTp' : x.mem (Pk + (K.length - 1 - k + (K.length - 1 - k)) + 1) = Tp := by
    rw [← hTp]; congr 1; omega
  have fK : Fits w (Pk + (K.length - 1 - k + (K.length - 1 - k)) + 2) := hfit.of_le (by omega)
  obtain ⟨dx1, dx2, dx3, -⟩ := startRoles C
  unfold testCode
  wram_exec [htK, hone, hrk, hrK, htwo, hSp', hTp', hrA, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HyperSplitW.exec (z₁.comap (b24 C)) (N := N) (f := f) (X := K[e].2) (Y := A)
      (by show z₁.regs xFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs xPx) K[e].2 f
          have e' : z₁.regs xPx = Sp := by subst hz₁; wram_simp
          rw [em₁, e']; exact hSe)
      (by show VSetAt w z₁.mem (z₁.regs xPy) A f
          have e' : z₁.regs xPy = Pa := by subst hz₁; wram_simp
          rw [em₁, e']; exact hA)
      hfit)
    renamed (abank_injective C _) with u₁ ⟨⟨-, -, -, -, hc₁, -, -, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hc₁' : u₁.regs xC1 = (K[e].2 ∩ A).card := hc₁
  have hfr₁' : u₁.regs xFr = f + HyperSplitW.alloc N := hfr₁
  have hCa : u₁.regs (abank C (le_24 C) HyperSplitW.c1) = (K[e].2 ∩ A).card := hc₁
  have hFa : u₁.regs (abank C (le_24 C) HyperSplitW.frontier) = f + HyperSplitW.alloc N := hfr₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁zero : u₁.regs rzero = 0 := by rw [k₁ rzero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁u : u₁.regs ru = Sp := by rw [k₁ ru (by simp)]; subst hz₁; wram_simp
  have u₁v : u₁.regs rv = Tp := by rw [k₁ rv (by simp)]; subst hz₁; wram_simp
  have hS₁ : VSetAt w u₁.mem Sp K[e].2 (f + HyperSplitW.alloc N) :=
    (hSe.mono_mem u₁low).mono (by omega)
  have hT₁ : LCosetAt w u₁.mem Tp K[e].1 (f + HyperSplitW.alloc N) :=
    (hTe.mono_mem u₁low).mono (by omega)
  have hkeep : ∀ r : Fin (7 + (41 + bkH C)), testKeep C r → u₁.regs r = x.regs r := by
    intro r hr
    rw [k₁ r (by omega)]; subst hz₁; wram_simp
  by_cases hE : K[e].2 ∩ A = ∅
  · have hc0 : (K[e].2 ∩ A).card = 0 := by rw [hE]; rfl
    wram_exec [hc₁', hfr₁', hCa, hFa, hc0, u₁zero, u₁one]
    refine ⟨by wram_simp [u₁u]; exact hS₁, by wram_simp [u₁v]; exact hT₁,
      by wram_simp; rw [ite_eq_left hE], by wram_simp, fun c hc => by wram_simp; rw [u₁low c hc],
      fun r hr => by wram_simp; exact hkeep r hr⟩
  · have hc0 : ¬ (K[e].2 ∩ A).card = 0 := fun h => hE (Finset.card_eq_zero.1 h)
    wram_exec [hc₁', hfr₁', hCa, hFa, hc0, u₁zero, u₁one]
    refine ⟨by wram_simp [u₁u]; exact hS₁, by wram_simp [u₁v]; exact hT₁,
      by wram_simp; rw [ite_eq_right hE], by wram_simp, fun c hc => by wram_simp; rw [u₁low c hc],
      fun r hr => by wram_simp; exact hkeep r hr⟩

set_option maxHeartbeats 8000000 in
/-- **Push one hyperedge**: `Label(S)↑V` and the two chain cells. -/
theorem push_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f N : ℕ}
    {S : Finset (Fin N)} {T : LCoset N} {L : List (LCoset N)} (hf : x.regs coFr = f)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hone : x.regs rone = 1)
    (hS : VSetAt w x.mem (x.regs ru) S f) (hT : LCosetAt w x.mem (x.regs rv) T f)
    (hL : MatchChainAt w x.mem (x.regs rch) L f) (hfit : Fits w (f + LiftLabelW.alloc C N + 4)) :
    ∃ y, ExecWithin w (pushCode C) x y (LiftLabelW.time C N + 20) ∧
      MatchChainAt w y.mem (y.regs rch) (T :: liftLabel O S :: L) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + LiftLabelW.alloc C N + 4 ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), pushKeep C r → y.regs r = x.regs r := by
  obtain ⟨Ps, hPs⟩ : ∃ v, x.regs ru = v := ⟨_, rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ v, x.regs rv = v := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ v, x.regs rch = v := ⟨_, rfl⟩
  rw [hPs] at hS
  rw [hPt] at hT
  rw [hPc] at hL
  have dl : (lPs (C := C)) ≠ lBeta ∧ (lPs (C := C)) ≠ lHalf ∧ (lPs (C := C)) ≠ lFr ∧
      (lBeta (C := C)) ≠ lHalf ∧ (lBeta (C := C)) ≠ lFr ∧ (lHalf (C := C)) ≠ lFr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro e; have := congrArg Fin.val e; simp [abank] at this
  obtain ⟨dl1, dl2, dl3, dl4, dl5, dl6⟩ := dl
  unfold pushCode
  wram_exec [hPs, hbeta, hhalf, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (LiftLabelW.exec C hw (z₁.comap (bll C)) (N := N) (f := f) (S := S)
      (by show z₁.regs lFr = f; subst hz₁; wram_simp)
      (by show z₁.regs lBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs lHalf = w / 2; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs lPs) S f; rw [em₁]; subst hz₁; wram_simp; exact hS)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨-, hL₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hL₁' : LCosetAt w u₁.mem (u₁.regs lRes) (liftLabel O S) (u₁.regs lFr) := hL₁
  have hlo₁' : f ≤ u₁.regs lFr := hlo₁
  have hhi₁' : u₁.regs lFr ≤ f + LiftLabelW.alloc C N := hhi₁
  obtain ⟨Nd, hNd⟩ : ∃ v, u₁.regs lRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs lFr = v := ⟨_, rfl⟩
  rw [hNd, hF₁] at hL₁'
  rw [hF₁] at hlo₁' hhi₁'
  have hNa : u₁.regs (abank C (le_ll C) LiftLabelW.res) = Nd := hNd
  have hFa : u₁.regs (abank C (le_ll C) LiftLabelW.frontier) = F₁ := hF₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁v : u₁.regs rv = Pt := by rw [k₁ rv (by simp)]; subst hz₁; wram_simp [hPt]
  have u₁ch : u₁.regs rch = Pc := by rw [k₁ rch (by simp)]; subst hz₁; wram_simp [hPc]
  have hT₁ : LCosetAt w u₁.mem Pt T F₁ := (hT.mono_mem u₁low).mono hlo₁'
  have hL₂ : MatchChainAt w u₁.mem Pc L F₁ := (hL.mono_mem u₁low).mono hlo₁'
  have fE : Fits w (F₁ + 4) := hfit.of_le (by omega)
  wram_exec [hNd, hF₁, hNa, hFa, u₁one, u₁v, u₁ch]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; rw [u₁low c hc],
    fun r hr => ?_⟩
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · sw19co_upd
      rw [hyperUpd_eq _ (by omega)]
      exact (hT₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · rw [hyperUpd_eq _ (by omega)]
      refine ⟨by omega, ?_, ?_⟩
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        exact (hL₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        exact (hL₂.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    rw [k₁ r (by omega)]; subst hz₁; wram_simp

/-- Membership of a register in one of the kept sets. -/
macro "hyper_keep_tac" : tactic =>
  `(tactic| first | (simp [baseKeep]; done) | (simp [testKeep]; done) | (simp [pushKeep]; done) |
    (simp [testKeep, baseKeep]; done) | (simp [pushKeep, baseKeep]; done))

/-- The invariant of a pass after `i` hyperedges (from the back), with the test value `b`, the
chain `L₀` before the pass, and `z₀`, `f₀` the state and frontier before the pass. -/
def BInv {N : ℕ} (A : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) (b : Bool)
    (L₀ : List (LCoset N)) (z₀ : Data (7 + (41 + bkH C))) (f₀ w : ℕ) (i : ℕ)
    (y : Data (7 + (41 + bkH C))) : Prop :=
  f₀ ≤ y.regs coFr ∧ y.regs coFr ≤ f₀ + i * baseStepAlloc C N ∧
    MatchChainAt w y.mem (y.regs rch) (hyperBasePart O A K b i ++ L₀) (y.regs coFr) ∧
    (∀ c < f₀, y.mem c = z₀.mem c) ∧
    ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → y.regs r = z₀.regs r

set_option maxHeartbeats 8000000 in
theorem base_step {w : ℕ} (hw : 2 ≤ w) {N f₀ Pk Pa : ℕ} {A : Finset (Fin N)}
    {K : List (LCoset N × Finset (Fin N))} {b : Bool} {L₀ : List (LCoset N)}
    {z₀ : Data (7 + (41 + bkH C))} (hK : HyperListAt w z₀.mem Pk K f₀)
    (hA : VSetAt w z₀.mem Pa A f₀) (hrK : z₀.regs rK = Pk) (hrA : z₀.regs rA = Pa)
    (htK : z₀.regs rtK = K.length) (hone : z₀.regs rone = 1) (htwo : z₀.regs rtwo = 2)
    (hzero : z₀.regs rzero = 0) (hwant : z₀.regs rwant = if b then 1 else 0)
    (hbeta : z₀.regs coBeta = radix w) (hhalf : z₀.regs coHalf = w / 2)
    (hfit : Fits w (f₀ + K.length * baseStepAlloc C N))
    (y : Data (7 + (41 + bkH C))) (hy : BInv C A K b L₀ z₀ f₀ w (y.regs rk) y)
    (hlt : y.regs rk < K.length) :
    ∃ z, ExecWithin w (baseBody C) y z (baseStepTime C N) ∧
      BInv C A K b L₀ z₀ f₀ w (y.regs rk + 1) z ∧ z.regs rk = y.regs rk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs rk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ylo, yhi, ych, ymem, yregs⟩ := hy
  have hsa : baseStepAlloc C N = HyperSplitW.alloc N + LiftLabelW.alloc C N + 4 := rfl
  have hst : baseStepTime C N = HyperSplitW.time N + LiftLabelW.time C N + 60 := rfl
  have hkA : k * baseStepAlloc C N + baseStepAlloc C N ≤ K.length * baseStepAlloc C N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  obtain ⟨F, hF⟩ : ∃ v, y.regs coFr = v := ⟨_, rfl⟩
  rw [hF] at ylo yhi ych
  have hKf := hK.1
  have hK₁ : HyperListAt w y.mem Pk K F := (hK.mono_mem ymem).mono ylo
  have hA₁ : VSetAt w y.mem Pa A F := (hA.mono_mem ymem).mono ylo
  have yk : ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → ∀ v, z₀.regs r = v → y.regs r = v :=
    fun r hr v hv => by rw [yregs r hr, hv]
  obtain ⟨y₁, hy₁, hS₁, hT₁, hp₁, hfr₁, hmem₁, hkeep₁⟩ :=
    test_exec C y (K := K) (A := A) hlt hF (yk rK (by hyper_keep_tac) _ hrK) (yk rA (by hyper_keep_tac) _ hrA)
      (yk rtK (by hyper_keep_tac) _ htK) hk (yk rone (by hyper_keep_tac) _ hone) (yk rtwo (by hyper_keep_tac) _ htwo)
      (yk rzero (by hyper_keep_tac) _ hzero) hK₁ hA₁ (hfit.of_le (by omega))
  have y₁k : y₁.regs rk = k := by rw [hkeep₁ rk (by hyper_keep_tac), hk]
  have y₁e : ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → y₁.regs r = z₀.regs r :=
    fun r hr => by rw [hkeep₁ r (Or.inl hr), yregs r hr]
  have y₁one : y₁.regs rone = 1 := by rw [y₁e rone (by hyper_keep_tac), hone]
  have y₁beta : y₁.regs coBeta = radix w := by rw [y₁e coBeta (by hyper_keep_tac), hbeta]
  have y₁half : y₁.regs coHalf = w / 2 := by rw [y₁e coHalf (by hyper_keep_tac), hhalf]
  have y₁want : y₁.regs rwant = if b then 1 else 0 := by rw [y₁e rwant (by hyper_keep_tac), hwant]
  have y₁ch : y₁.regs rch = y.regs rch := hkeep₁ rch (by hyper_keep_tac)
  have hch₁ : MatchChainAt w y₁.mem (y₁.regs rch) (hyperBasePart O A K b k ++ L₀)
      (F + HyperSplitW.alloc N) := by
    rw [y₁ch]; exact (ych.mono_mem hmem₁).mono (by omega)
  rw [← hfr₁] at hch₁
  have hsucc := hyperBasePart_succ O A K b hlt
  have hk1 : (k + 1) * baseStepAlloc C N = k * baseStepAlloc C N + baseStepAlloc C N :=
    Nat.succ_mul _ _
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold baseBody
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases hpush : decide (K[K.length - 1 - k].2 ∩ A = ∅) = b
  · have hpe : y₁.regs rp2 = y₁.regs rwant := by
      rw [hp₁, y₁want]
      cases b <;> by_cases h : K[K.length - 1 - k].2 ∩ A = ∅ <;> simp_all
    wram_exec [hpe]
    obtain ⟨y₂, hy₂, hch₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      push_exec C hw y₁ rfl y₁beta y₁half y₁one hS₁ hT₁ hch₁
        (hfit.of_le (by rw [hfr₁]; omega))
    have y₂k : y₂.regs rk = k := by rw [hkeep₂ rk (by hyper_keep_tac), y₁k]
    have y₂one : y₂.regs rone = 1 := by rw [hkeep₂ rone (by hyper_keep_tac), y₁one]
    refine WP.of_execWithin hy₂ ?_
    wram_exec [y₂k, y₂one]
    refine ⟨⟨by wram_simp; omega, by wram_simp; rw [hk1]; omega, ?_,
      fun c hc => by wram_simp; rw [hmem₂ c (by omega), hmem₁ c (by omega), ymem c hc],
      fun r hr => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [hsucc, ite_eq_left hpush, List.append_assoc]
      exact hch₂
    · wram_simp
      rw [hkeep₂ r (Or.inl hr), hkeep₁ r (Or.inl hr), yregs r hr]
  · have hpne : ¬ y₁.regs rp2 = y₁.regs rwant := by
      rw [hp₁, y₁want]
      cases b <;> by_cases h : K[K.length - 1 - k].2 ∩ A = ∅ <;> simp_all
    wram_exec [hpne, y₁k, y₁one]
    refine ⟨⟨by wram_simp; omega, by wram_simp; rw [hk1]; omega, ?_,
      fun c hc => by wram_simp; rw [hmem₁ c (by omega), ymem c hc],
      fun r hr => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [hsucc, ite_eq_right hpush, List.nil_append]
      exact hch₁
    · wram_simp
      rw [hkeep₁ r (Or.inl hr), yregs r hr]

set_option maxHeartbeats 16000000 in
/-- **The base case on the word RAM** (`|A| ≤ 1`): the chain of `hyperBaseList (liftLabel O) x`,
the request of CL_Int on its first coset, the frame of the iterated instance. -/
theorem base_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f Pk Pa N : ℕ}
    {xi : HyperInst N} {D : LCoset N} (hKne : xi.K ≠ []) (hf : x.regs coFr = f)
    (hone : x.regs rone = 1) (hzero : x.regs rzero = 0) (htwo : x.regs rtwo = 2)
    (hthree : x.regs rthree = 3) (hN : x.regs rN = N) (hrK : x.regs rK = Pk)
    (hrA : x.regs rA = Pa) (htK : x.regs rtK = xi.K.length) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hK : HyperListAt w x.mem Pk xi.K f)
    (hA : VSetAt w x.mem Pa xi.A f) (hD : LCosetAt w x.mem (x.regs rD) D f)
    (hfit : Fits w (f + baseAlloc C N xi.K.length)) :
    ∃ y, ExecWithin w (baseCode C) x y (baseTime C N xi.K.length) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (hyperIterIntStart N (hyperBaseList (liftLabel O) xi) D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + baseAlloc C N xi.K.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs rD = v := ⟨_, rfl⟩
  rw [hPd] at hD
  have hal : baseAlloc C N xi.K.length = 2 * (xi.K.length * baseStepAlloc C N) + 12 := rfl
  have htm : baseTime C N xi.K.length =
      2 * (xi.K.length * (baseStepTime C N + 2) + 2) + 50 := rfl
  have hKf := hK.1
  unfold baseCode
  -- the first pass: `S ∩ A ≠ ∅`
  wram_exec [hzero]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁k : z₁.regs rk = 0 := by subst hz₁; wram_simp
  have z₁r : ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → r.val ≠ 40 → z₁.regs r = x.regs r := by
    intro r hr h40; subst hz₁; wram_simp
  have hI₁ : BInv C xi.A xi.K false [] z₁ f w (z₁.regs rk) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp [hf]; omega, by subst hz₁; wram_simp [hf]; omega, ?_,
      fun c _ => rfl,
      fun r _ => rfl⟩
    rw [hyperBasePart_zero]; trivial
  obtain ⟨y₂, hy₂, ⟨y₂lo, y₂hi, y₂ch, y₂mem, y₂regs⟩, y₂k⟩ :=
    ExecWithin.loop_count (index := rk) (limit := rtK) (body := baseBody C) (N := xi.K.length)
      (T := baseStepTime C N) (BInv C xi.A xi.K false [] z₁ f w)
      (fun z hz => by rw [hz.2.2.2.2 rtK (by hyper_keep_tac), z₁r rtK (by hyper_keep_tac)
        (by simp), htK])
      (base_step C hw (z₀ := z₁) (by rw [em₁]; exact hK) (by rw [em₁]; exact hA)
        (by rw [z₁r rK (by hyper_keep_tac) (by simp), hrK])
        (by rw [z₁r rA (by hyper_keep_tac) (by simp), hrA])
        (by rw [z₁r rtK (by hyper_keep_tac) (by simp), htK])
        (by rw [z₁r rone (by hyper_keep_tac) (by simp), hone])
        (by rw [z₁r rtwo (by hyper_keep_tac) (by simp), htwo])
        (by rw [z₁r rzero (by hyper_keep_tac) (by simp), hzero])
        (by subst hz₁; wram_simp [hzero]; simp)
        (by rw [z₁r coBeta (by hyper_keep_tac) (by simp), hbeta])
        (by rw [z₁r coHalf (by hyper_keep_tac) (by simp), hhalf])
        (hfit.of_le (by omega)))
      (by omega) hI₁
  rw [z₁k, Nat.sub_zero] at hy₂
  rw [List.append_nil] at y₂ch
  have y₂e : ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → r.val ≠ 40 → y₂.regs r = x.regs r :=
    fun r hr h40 => by rw [y₂regs r hr, z₁r r hr h40]
  have y₂one : y₂.regs rone = 1 := by rw [y₂e rone (by hyper_keep_tac) (by simp), hone]
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs coFr = v := ⟨_, rfl⟩
  rw [hF₂] at y₂lo y₂hi y₂ch
  have y₂low : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [y₂mem c hc, em₁]
  refine WP.of_execWithin hy₂ ?_
  -- the second pass: `S ∩ A = ∅`
  wram_exec [y₂one]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = y₂.mem := by subst hz₃; rfl
  have z₃k : z₃.regs rk = 0 := by subst hz₃; wram_simp
  have z₃r : ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → r.val ≠ 40 → z₃.regs r = x.regs r := by
    intro r hr h40; rw [← y₂e r hr h40]; subst hz₃; wram_simp
  have z₃fr : z₃.regs coFr = F₂ := by rw [← hF₂]; subst hz₃; wram_simp
  have z₃ch : z₃.regs rch = y₂.regs rch := by subst hz₃; wram_simp
  have hI₃ : BInv C xi.A xi.K true (hyperBasePart O xi.A xi.K false xi.K.length) z₃ F₂ w
      (z₃.regs rk) z₃ := by
    rw [z₃k]
    refine ⟨by omega, by omega, ?_, fun c _ => rfl, fun r _ => rfl⟩
    rw [hyperBasePart_zero, List.nil_append, z₃fr, z₃ch, em₃]
    exact y₂ch
  have hK₃ : HyperListAt w z₃.mem Pk xi.K F₂ :=
    (hK.mono_mem fun c hc => by rw [em₃, y₂low c hc]).mono y₂lo
  have hA₃ : VSetAt w z₃.mem Pa xi.A F₂ :=
    (hA.mono_mem fun c hc => by rw [em₃, y₂low c hc]).mono y₂lo
  obtain ⟨y₄, hy₄, ⟨y₄lo, y₄hi, y₄ch, y₄mem, y₄regs⟩, y₄k⟩ :=
    ExecWithin.loop_count (index := rk) (limit := rtK) (body := baseBody C) (N := xi.K.length)
      (T := baseStepTime C N)
      (BInv C xi.A xi.K true (hyperBasePart O xi.A xi.K false xi.K.length) z₃ F₂ w)
      (fun z hz => by rw [hz.2.2.2.2 rtK (by hyper_keep_tac), z₃r rtK (by hyper_keep_tac)
        (by simp), htK])
      (base_step C hw (z₀ := z₃) hK₃ hA₃
        (by rw [z₃r rK (by hyper_keep_tac) (by simp), hrK])
        (by rw [z₃r rA (by hyper_keep_tac) (by simp), hrA])
        (by rw [z₃r rtK (by hyper_keep_tac) (by simp), htK])
        (by rw [z₃r rone (by hyper_keep_tac) (by simp), hone])
        (by rw [z₃r rtwo (by hyper_keep_tac) (by simp), htwo])
        (by rw [z₃r rzero (by hyper_keep_tac) (by simp), hzero])
        (by subst hz₃; wram_simp [y₂one])
        (by rw [z₃r coBeta (by hyper_keep_tac) (by simp), hbeta])
        (by rw [z₃r coHalf (by hyper_keep_tac) (by simp), hhalf])
        (hfit.of_le (by omega)))
      (by omega) hI₃
  rw [z₃k, Nat.sub_zero] at hy₄
  rw [← hyperBaseList_eq_parts] at y₄ch
  have y₄e : ∀ r : Fin (7 + (41 + bkH C)), baseKeep C r → r.val ≠ 40 → y₄.regs r = x.regs r :=
    fun r hr h40 => by rw [y₄regs r hr, z₃r r hr h40]
  have y₄low : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [y₄mem c (by omega), em₃, y₂low c hc]
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs coFr = v := ⟨_, rfl⟩
  rw [hF₄] at y₄lo y₄hi y₄ch
  obtain ⟨Q, hQ⟩ : ∃ v, y₄.regs rch = v := ⟨_, rfl⟩
  rw [hQ] at y₄ch
  have hlen := length_hyperBaseList_eq O xi
  have hD₄ : LCosetAt w y₄.mem Pd D F₄ := (hD.mono_mem y₄low).mono (by omega)
  refine WP.of_execWithin hy₄ ?_
  -- the request and the frame
  generalize hbl : hyperBaseList (liftLabel O) xi = bl at y₄ch hlen
  cases bl with
  | nil => simp at hlen; exact absurd hlen hKne
  | cons T rest =>
    obtain ⟨hQf, hT, hnext⟩ := y₄ch
    obtain ⟨Tp, hTp⟩ : ∃ v, y₄.mem Q = v := ⟨_, rfl⟩
    obtain ⟨Nx, hNx⟩ : ∃ v, y₄.mem (Q + 1) = v := ⟨_, rfl⟩
    rw [hTp] at hT
    rw [hNx] at hnext
    have hrl : rest.length = 2 * xi.K.length - 1 := by simp at hlen; omega
    have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
    have f2t : Fits w (xi.K.length + xi.K.length) := hfit.of_le (by omega)
    wram_exec [hQ, hTp, hNx, hF₄, y₄e rone (by hyper_keep_tac) (by simp) ▸ hone,
      y₄e rtwo (by hyper_keep_tac) (by simp) ▸ htwo,
      y₄e rthree (by hyper_keep_tac) (by simp) ▸ hthree,
      y₄e rzero (by hyper_keep_tac) (by simp) ▸ hzero,
      y₄e rN (by hyper_keep_tac) (by simp) ▸ hN,
      y₄e rD (by hyper_keep_tac) (by simp) ▸ hPd,
      y₄e rtK (by hyper_keep_tac) (by simp) ▸ htK]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact y₄low c hc, fun j hj h₁ h₂ => ?_⟩
    · show GYieldAt coRep (hyperStateAt O) w _ _ (.call (.int N T D) (.iterInt N rest)) _
      refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
        · show LCosetAt w _ _ T _
          wram_simp
          exact (hT.mono_mem fun c hc => by sw19co_upd).mono (by omega)
        · show LCosetAt w _ _ D _
          wram_simp
          exact (hD₄.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_,
          by wram_simp; omega, by wram_simp; omega⟩
        wram_simp
        exact (hnext.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      have h5 : j.val ≠ 5 := fun h => h₁ (Fin.ext h)
      have h6 : j.val ≠ 6 := fun h => h₂ (Fin.ext h)
      exact y₄e j (Or.inl (by omega)) (by omega)

end Segments

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
