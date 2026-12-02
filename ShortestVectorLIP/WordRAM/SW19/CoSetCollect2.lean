import ShortestVectorLIP.WordRAM.SW19.CoSetFinal5

/-!
# [SW19, Lemma 15] on the word RAM: the collections of CL_Set, part 2 (M9, W5)

**One resumption of a collection** `eqMix` (kind `4`) or `ne` (kind `5`) of the coroutine `setCo O`
(`WordRAM/SW19/CoSet.lean`) on the word RAM: `phaseR` (the frame, `Λ = a.get N`, the new chain cell;
`WordRAM/SW19/CoSetCollect.lean`), then the request of the next bundle (`nextCode`) or the final
(`final4`, `final5`; `WordRAM/SW19/CoSetFinal5.lean`). It proves no numbered statement of [SW19] or
of the paper.

## Main results

* `setCoResume_eqMix_eq`, `setCoResume_ne_eq`: the resumptions of the collections, unfolded;
* `CollectResumeW.program4 C`, `program5 C`; their costs `time4 C s a`, `alloc4 C s a`,
  `time5 C s a`, `alloc5 C s a` (the next request or the final, by the index);
* **`exec4`**, **`exec5`**: one resumption of a state of kind `4` (resp. `5`) is
  `setCoResume O s a`, within `time4 C s a` (resp. `time5`) instructions and `alloc4 C s a`
  (resp. `alloc5`) cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

variable {O : MembershipOracle}

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- The resumption of the case `1 < s < t`, unfolded: the next bundle, or the final on all answers
in order. -/
theorem setCoResume_eqMix_eq (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    setCoResume O (.eqMix N x D bs i acc) a =
      if h : i + 1 < bs.length then
        .call (.set N ((bs.map (eqBundleInst minOrbit x))[i + 1]'(by rw [List.length_map]; exact h))
          D) (.eqMix N x D bs (i + 1) (a.get N :: acc))
      else setEqFin O x D bs (a.get N :: acc).reverse := by
  rw [setCoResume_eqMix, collectStep]
  by_cases h : i + 1 < bs.length
  · rw [dite_eq_left (by rw [List.length_map]; exact h), dite_eq_left h, List.getElem_map,
      List.getElem_map]
  · rw [dite_eq_right (by rw [List.length_map]; exact h), dite_eq_right h]

/-- The resumption of the case "some `A_{i,1}` differ", unfolded. -/
theorem setCoResume_ne_eq (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    setCoResume O (.ne N x D bs i acc) a =
      if h : i + 1 < bs.length then
        .call (.set N ((bs.map (neInst x))[i + 1]'(by rw [List.length_map]; exact h)) D)
          (.ne N x D bs (i + 1) (a.get N :: acc))
      else setNeFin O x D bs (a.get N :: acc).reverse := by
  rw [setCoResume_ne, collectStep]
  by_cases h : i + 1 < bs.length
  · rw [dite_eq_left (by rw [List.length_map]; exact h), dite_eq_left h, List.getElem_map,
      List.getElem_map]
  · rw [dite_eq_right (by rw [List.length_map]; exact h), dite_eq_right h]

end LevelF

namespace CollectResumeW

/-! ### Programs -/

section Program

variable (C : MembershipCode O)

/-- **One resumption of the case `1 < s < t`** (kind `4`). -/
def program4 : Code .standard (40 + bkS C) := ram[
  ⟪phaseR C⟫; if i1 < len then [ ⟪nextCode C 4⟫ ] else [ ⟪final4 C⟫ ] ]

/-- **One resumption of the case "some `A_{i,1}` differ"** (kind `5`). -/
def program5 : Code .standard (40 + bkS C) := ram[
  ⟪phaseR C⟫; if i1 < len then [ ⟪nextCode C 5⟫ ] else [ ⟪final5 C⟫ ] ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The largest number of pairs of the bundle instances. -/
abbrev tmOf {N : ℕ} (ys : List (SetInst N)) : ℕ := instMax (fun y => y.L.length) ys
/-- The largest number of generators of the bundle instances. -/
abbrev gmOf {N : ℕ} (ys : List (SetInst N)) : ℕ := instMax (fun y => setGens y.L) ys
/-- The largest size of the objects of the bundle instances. -/
abbrev nmOf {N : ℕ} (ys : List (SetInst N)) : ℕ := instMax (fun y => Keys.objSize (setEmb y)) ys

/-- **The instruction bound of one resumption of kind `4`.** -/
def time4 : SetCoSt → Ans → ℕ
  | .eqMix N x _ bs i _, _ =>
    tR N + 10 + if i + 1 < bs.length then tNext else
      finTime4 C N bs.length (tmOf (bs.map (eqBundleInst minOrbit x)))
        (gmOf (bs.map (eqBundleInst minOrbit x))) (nmOf (bs.map (eqBundleInst minOrbit x)))
  | _, _ => 0

/-- **The cells of one resumption of kind `4`.** -/
def alloc4 : SetCoSt → Ans → ℕ
  | .eqMix N x _ bs i _, _ =>
    AnsGetW.alloc N + 2 + if i + 1 < bs.length then 15 else
      finAlloc4 C N bs.length (tmOf (bs.map (eqBundleInst minOrbit x)))
        (gmOf (bs.map (eqBundleInst minOrbit x))) (nmOf (bs.map (eqBundleInst minOrbit x)))
  | _, _ => 0

/-- **The instruction bound of one resumption of kind `5`.** -/
def time5 : SetCoSt → Ans → ℕ
  | .ne N x _ bs i _, _ =>
    tR N + 10 + if i + 1 < bs.length then tNext else
      finTime5 C N bs.length (tmOf (bs.map (neInst x))) (gmOf (bs.map (neInst x)))
        (nmOf (bs.map (neInst x)))
  | _, _ => 0

/-- **The cells of one resumption of kind `5`.** -/
def alloc5 : SetCoSt → Ans → ℕ
  | .ne N x _ bs i _, _ =>
    AnsGetW.alloc N + 2 + if i + 1 < bs.length then 15 else
      finAlloc5 C N bs.length (tmOf (bs.map (neInst x))) (gmOf (bs.map (neInst x)))
        (nmOf (bs.map (neInst x)))
  | _, _ => 0

end Costs

/-! ### One resumption -/

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **One resumption of the case `1 < s < t` on the word RAM** (refines `setCoResume O` on the
states of kind `4`, `O` the oracle of `C`). With a state `eqMix N x D bs i acc` at `pf`
(`SetStateAt`) and an answer `a` at `pa` (`CoAnsAt`), below the frontier `f`, `radix w` in `beta`,
`w / 2` in `half`, and `f + alloc4 C s a` fitting a word, the program writes the outcome record of
`setCoResume O s a` at the address in `res`, within `time4 C s a` instructions; the frontier ends in
`[f, f + alloc4 C s a]`, memory below `f` and the registers `pf`, `pa`, `beta`, `half` are
unchanged. -/
theorem exec4 {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkS C)) {f N : ℕ} {xs : SetInst N}
    {D : LCoset N} {bs : List (List (LCoset N × LCoset N))} {i : ℕ} {acc : List (LCoset N)}
    {a : Ans} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hst : SetStateAt O w x.mem (x.regs pf) (.eqMix N xs D bs i acc) f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + alloc4 C (.eqMix N xs D bs i acc) a)) :
    ∃ y, ExecWithin w (program4 C) x y (time4 C (.eqMix N xs D bs i acc) a) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res)
        (setCoResume O (.eqMix N xs D bs i acc) a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc4 C (.eqMix N xs D bs i acc) a ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 6 → r ≠ frontier → r ≠ res → y.regs r = x.regs r := by
  obtain ⟨p, hp⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  rw [hp] at hst
  obtain ⟨hpf, -, -, hreq, hys, hi, hilt, hlen, hch, hΓ, hA⟩ := hst
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (p + 2) = v := ⟨_, rfl⟩
  rw [hQ] at hreq
  obtain ⟨Ya, hYa⟩ : ∃ v, x.mem (p + 3) = v := ⟨_, rfl⟩
  rw [hYa] at hys
  have hQf := hreq.lt
  have hN : x.mem (Q + 1) = N := hreq.size
  have hYf := hys.1
  rw [List.length_map] at hYf
  have hlenY : x.mem Ya = (bs.map (eqBundleInst minOrbit xs)).length := hys.2.1
  set ys := bs.map (eqBundleInst minOrbit xs) with hys_def
  set tm := tmOf ys with htm_def
  set gm := gmOf ys with hgm_def
  set nm := nmOf ys with hnm_def
  have hal : alloc4 C (.eqMix N xs D bs i acc) a = AnsGetW.alloc N + 2 +
      if i + 1 < bs.length then 15 else finAlloc4 C N bs.length tm gm nm := rfl
  have htmE : time4 C (.eqMix N xs D bs i acc) a = tR N + 10 +
      if i + 1 < bs.length then tNext else finTime4 C N bs.length tm gm nm := rfl
  have hGA : AnsGetW.alloc N = N + 5 := rfl
  have hfitR : Fits w (f + AnsGetW.alloc N + 2) := hfit.of_le (by rw [hal]; omega)
  -- the frame and the answer
  obtain ⟨y₁, hy₁, y₁zero, y₁one, y₁q, y₁pbs, y₁ii, y₁g6, y₁g7, y₁nn, y₁len, y₁i1, hch₁, y₁lo,
      y₁fr, y₁hi, y₁low, y₁regs⟩ :=
    phaseR_exec C x (f := f) (p := p) (Q := Q) (N := N) (i := i) (Len := ys.length) (acc := acc)
      (a := a) hf hp
      (by omega) hQ (by omega) hN hi (by omega) (by rw [hYa]; exact hlenY) hch ha
      (by rw [hYa]; omega) hfitR
  rw [hYa] at y₁pbs
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs nch = v := ⟨_, rfl⟩
  rw [hF₁] at hch₁ y₁lo y₁fr y₁hi
  rw [y₁fr] at hch₁
  have hreq₁ : CoReqAt w y₁.mem Q (.set N xs D) (F₁ + 2) := (hreq.mono_mem y₁low).mono (by omega)
  have hys₁ : SetInstListAt w y₁.mem Ya ys (F₁ + 2) := (hys.mono_mem y₁low).mono (by omega)
  have hΓ₁ : LCosetListAt w y₁.mem (x.mem (p + 6)) (bs.map (eqGamma minOrbit (liftRestr O) xs))
      (F₁ + 2) := (hΓ.mono_mem y₁low).mono (by omega)
  have hA₁ : VSetAt w y₁.mem (x.mem (p + 7)) (eqA1 minOrbit xs) (F₁ + 2) :=
    (hA.mono_mem y₁low).mono (by omega)
  have y₁beta : y₁.regs beta = radix w := by rw [y₁regs beta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [y₁regs half (by simp) (by simp), hhalf]
  unfold program4
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  rw [setCoResume_eqMix_eq]
  by_cases hnx : i + 1 < bs.length
  · -- the next bundle
    have hnx' : i + 1 < ys.length := by rw [hys_def, List.length_map]; exact hnx
    rw [dite_eq_left hnx]
    wram_exec [y₁i1, y₁len, hnx']
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₁.mem := by subst hz₃; rfl
    have z₃r : ∀ r : Fin (40 + bkS C), z₃.regs r = y₁.regs r := fun r => by subst hz₃; rfl
    have hst4 : ∀ {m : ℕ → ℕ} {p' f' : ℕ}, F₁ + 2 ≤ p' → p' + 7 < f' →
        (∀ c < F₁ + 2, m c = z₃.mem c) → m p' = 4 → m (p' + 1) = 4 → m (p' + 2) = Q →
        m (p' + 3) = Ya → m (p' + 4) = i + 1 → m (p' + 5) = z₃.regs nch →
        m (p' + 6) = z₃.regs g6 → m (p' + 7) = z₃.regs g7 →
        SetStateAt O w m p' (.eqMix N xs D bs (i + 1) (a.get N :: acc)) f' := by
      intro m p' f' hFp hp7 hm e0 e1 e2 e3 e4 e5 e6 e7
      have hm' : ∀ c < F₁ + 2, m c = y₁.mem c := fun c hc => by rw [hm c hc, em₃]
      refine ⟨hp7, e0, e1, ?_, ?_, e4, hnx, by rw [List.length_cons, hlen], ?_, ?_, ?_⟩
      · rw [e2]; exact (hreq₁.mono_mem hm').mono (by omega)
      · rw [e3]; exact (hys₁.mono_mem hm').mono (by omega)
      · rw [e5, z₃r, hF₁]; exact (hch₁.mono_mem hm').mono (by omega)
      · rw [e6, z₃r, y₁g6]; exact (hΓ₁.mono_mem hm').mono (by omega)
      · rw [e7, z₃r, y₁g7]; exact (hA₁.mono_mem hm').mono (by omega)
    obtain ⟨y₄, hy₄, hY₄, hfr₄, hmem₄, hkeep₄⟩ :=
      next_exec C 4 (by omega) z₃ (F := F₁ + 2) (Qa := Q) (Ysa := Ya) (x := xs) (D := D) (ys := ys)
        (i := i) (st := .eqMix N xs D bs (i + 1) (a.get N :: acc))
        (by rw [z₃r, y₁fr]) (by rw [z₃r, y₁zero]) (by rw [z₃r, y₁one]) (by rw [z₃r, y₁q])
        (by rw [em₃]; exact hreq₁) (by rw [z₃r, y₁pbs]) (by rw [em₃]; exact hys₁)
        (by rw [z₃r, y₁i1]) hnx' (by rw [z₃r, y₁nn])
        hst4
        (hfit.of_le (by rw [hal, ite_eq_left hnx]; omega))
    refine WP.of_execWithin hy₄ ⟨by rw [htmE, ite_eq_left hnx]; omega, hY₄, by omega,
      by rw [hfr₄, hal, ite_eq_left hnx]; omega,
      fun c hc => by rw [hmem₄ c (by omega), em₃, y₁low c hc], fun r hr h₁ h₂ => ?_⟩
    rw [hkeep₄ r hr h₁ h₂, z₃r, y₁regs r hr h₁]
  · -- the final
    have hnx' : ¬i + 1 < ys.length := by rw [hys_def, List.length_map]; exact hnx
    have hbl : i + 1 = bs.length := by omega
    rw [dite_eq_right hnx]
    wram_exec [y₁i1, y₁len, hnx']
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₁.mem := by subst hz₃; rfl
    have z₃r : ∀ r : Fin (40 + bkS C), z₃.regs r = y₁.regs r := fun r => by subst hz₃; rfl
    obtain ⟨y₄, hy₄, hY₄, hlo₄, hhi₄, hmem₄, hkeep₄⟩ :=
      final4_exec C hw z₃ (F := F₁ + 2) (Q := Q) (N := N) (n := bs.length) (tm := tm) (gm := gm)
        (nm := nm) (x := xs) (D := D) (bs := bs) (l := a.get N :: acc)
        (by rw [z₃r, y₁fr]) (by rw [z₃r, y₁one]) (by rw [z₃r, y₁zero]) (by rw [z₃r, y₁beta])
        (by rw [z₃r, y₁half]) (by rw [z₃r, y₁q]) (by rw [em₃]; exact hreq₁) (by rw [z₃r, y₁nn])
        (by rw [em₃, z₃r, y₁pbs]; exact hys₁) (by rw [em₃, z₃r, y₁g6]; exact hΓ₁)
        (by rw [em₃, z₃r, y₁g7]; exact hA₁) (by rw [em₃, z₃r, hF₁]; exact hch₁)
        (by rw [List.length_cons, hlen, hbl]) rfl (by rw [z₃r, y₁i1, hbl])
        (fun y hy => le_instMax (g := fun y => y.L.length) hy)
        (fun y hy => le_instMax (g := fun y => setGens y.L) hy)
        (fun y hy => le_instMax (g := fun y => Keys.objSize (setEmb y)) hy)
        (hfit.of_le (by rw [hal, ite_eq_right hnx]; omega))
    refine WP.of_execWithin hy₄ ⟨by rw [htmE, ite_eq_right hnx]; omega, hY₄, by omega,
      by rw [hal, ite_eq_right hnx]; omega,
      fun c hc => by rw [hmem₄ c (by omega), em₃, y₁low c hc], fun r hr h₁ h₂ => ?_⟩
    rw [hkeep₄ r hr h₁ h₂, z₃r, y₁regs r hr h₁]

set_option maxHeartbeats 16000000 in
/-- **One resumption of the case "some `A_{i,1}` differ" on the word RAM** (refines
`setCoResume O` on the states of kind `5`), as `exec4`. -/
theorem exec5 {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkS C)) {f N : ℕ} {xs : SetInst N}
    {D : LCoset N} {bs : List (List (LCoset N × LCoset N))} {i : ℕ} {acc : List (LCoset N)}
    {a : Ans} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hst : SetStateAt O w x.mem (x.regs pf) (.ne N xs D bs i acc) f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + alloc5 C (.ne N xs D bs i acc) a)) :
    ∃ y, ExecWithin w (program5 C) x y (time5 C (.ne N xs D bs i acc) a) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res)
        (setCoResume O (.ne N xs D bs i acc) a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc5 C (.ne N xs D bs i acc) a ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 6 → r ≠ frontier → r ≠ res → y.regs r = x.regs r := by
  obtain ⟨p, hp⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  rw [hp] at hst
  obtain ⟨hpf, -, -, hreq, hys, hi, hilt, hlen, hch, hS⟩ := hst
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (p + 2) = v := ⟨_, rfl⟩
  rw [hQ] at hreq
  obtain ⟨Ya, hYa⟩ : ∃ v, x.mem (p + 3) = v := ⟨_, rfl⟩
  rw [hYa] at hys
  have hQf := hreq.lt
  have hN : x.mem (Q + 1) = N := hreq.size
  have hYf := hys.1
  rw [List.length_map] at hYf
  have hlenY : x.mem Ya = (bs.map (neInst xs)).length := hys.2.1
  set ys := bs.map (neInst xs) with hys_def
  set tm := tmOf ys with htm_def
  set gm := gmOf ys with hgm_def
  set nm := nmOf ys with hnm_def
  have hal : alloc5 C (.ne N xs D bs i acc) a = AnsGetW.alloc N + 2 +
      if i + 1 < bs.length then 15 else finAlloc5 C N bs.length tm gm nm := rfl
  have htmE : time5 C (.ne N xs D bs i acc) a = tR N + 10 +
      if i + 1 < bs.length then tNext else finTime5 C N bs.length tm gm nm := rfl
  have hGA : AnsGetW.alloc N = N + 5 := rfl
  have hfitR : Fits w (f + AnsGetW.alloc N + 2) := hfit.of_le (by rw [hal]; omega)
  -- the frame and the answer
  obtain ⟨y₁, hy₁, y₁zero, y₁one, y₁q, y₁pbs, y₁ii, y₁g6, y₁g7, y₁nn, y₁len, y₁i1, hch₁, y₁lo,
      y₁fr, y₁hi, y₁low, y₁regs⟩ :=
    phaseR_exec C x (f := f) (p := p) (Q := Q) (N := N) (i := i) (Len := ys.length) (acc := acc)
      (a := a) hf hp
      (by omega) hQ (by omega) hN hi (by omega) (by rw [hYa]; exact hlenY) hch ha
      (by rw [hYa]; omega) hfitR
  rw [hYa] at y₁pbs
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs nch = v := ⟨_, rfl⟩
  rw [hF₁] at hch₁ y₁lo y₁fr y₁hi
  rw [y₁fr] at hch₁
  have hreq₁ : CoReqAt w y₁.mem Q (.set N xs D) (F₁ + 2) := (hreq.mono_mem y₁low).mono (by omega)
  have hys₁ : SetInstListAt w y₁.mem Ya ys (F₁ + 2) := (hys.mono_mem y₁low).mono (by omega)
  have hS₁ : VSetListAt w y₁.mem (x.mem (p + 6)) (bs.map fun b => minOrbit (firstPair b).2 xs.A)
      (F₁ + 2) := (hS.mono_mem y₁low).mono (by omega)
  have y₁beta : y₁.regs beta = radix w := by rw [y₁regs beta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [y₁regs half (by simp) (by simp), hhalf]
  unfold program5
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  rw [setCoResume_ne_eq]
  by_cases hnx : i + 1 < bs.length
  · -- the next bundle
    have hnx' : i + 1 < ys.length := by rw [hys_def, List.length_map]; exact hnx
    rw [dite_eq_left hnx]
    wram_exec [y₁i1, y₁len, hnx']
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₁.mem := by subst hz₃; rfl
    have z₃r : ∀ r : Fin (40 + bkS C), z₃.regs r = y₁.regs r := fun r => by subst hz₃; rfl
    have hst5 : ∀ {m : ℕ → ℕ} {p' f' : ℕ}, F₁ + 2 ≤ p' → p' + 7 < f' →
        (∀ c < F₁ + 2, m c = z₃.mem c) → m p' = 4 → m (p' + 1) = 5 → m (p' + 2) = Q →
        m (p' + 3) = Ya → m (p' + 4) = i + 1 → m (p' + 5) = z₃.regs nch →
        m (p' + 6) = z₃.regs g6 → m (p' + 7) = z₃.regs g7 →
        SetStateAt O w m p' (.ne N xs D bs (i + 1) (a.get N :: acc)) f' := by
      intro m p' f' hFp hp7 hm e0 e1 e2 e3 e4 e5 e6 _
      have hm' : ∀ c < F₁ + 2, m c = y₁.mem c := fun c hc => by rw [hm c hc, em₃]
      refine ⟨by omega, e0, e1, ?_, ?_, e4, hnx, by rw [List.length_cons, hlen], ?_, ?_⟩
      · rw [e2]; exact (hreq₁.mono_mem hm').mono (by omega)
      · rw [e3]; exact (hys₁.mono_mem hm').mono (by omega)
      · rw [e5, z₃r, hF₁]; exact (hch₁.mono_mem hm').mono (by omega)
      · rw [e6, z₃r, y₁g6]; exact (hS₁.mono_mem hm').mono (by omega)
    obtain ⟨y₄, hy₄, hY₄, hfr₄, hmem₄, hkeep₄⟩ :=
      next_exec C 5 (by omega) z₃ (F := F₁ + 2) (Qa := Q) (Ysa := Ya) (x := xs) (D := D) (ys := ys)
        (i := i) (st := .ne N xs D bs (i + 1) (a.get N :: acc))
        (by rw [z₃r, y₁fr]) (by rw [z₃r, y₁zero]) (by rw [z₃r, y₁one]) (by rw [z₃r, y₁q])
        (by rw [em₃]; exact hreq₁) (by rw [z₃r, y₁pbs]) (by rw [em₃]; exact hys₁)
        (by rw [z₃r, y₁i1]) hnx' (by rw [z₃r, y₁nn])
        hst5
        (hfit.of_le (by rw [hal, ite_eq_left hnx]; omega))
    refine WP.of_execWithin hy₄ ⟨by rw [htmE, ite_eq_left hnx]; omega, hY₄, by omega,
      by rw [hfr₄, hal, ite_eq_left hnx]; omega,
      fun c hc => by rw [hmem₄ c (by omega), em₃, y₁low c hc], fun r hr h₁ h₂ => ?_⟩
    rw [hkeep₄ r hr h₁ h₂, z₃r, y₁regs r hr h₁]
  · -- the final
    have hnx' : ¬i + 1 < ys.length := by rw [hys_def, List.length_map]; exact hnx
    have hbl : i + 1 = bs.length := by omega
    rw [dite_eq_right hnx]
    wram_exec [y₁i1, y₁len, hnx']
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₁.mem := by subst hz₃; rfl
    have z₃r : ∀ r : Fin (40 + bkS C), z₃.regs r = y₁.regs r := fun r => by subst hz₃; rfl
    obtain ⟨y₄, hy₄, hY₄, hlo₄, hhi₄, hmem₄, hkeep₄⟩ :=
      final5_exec C hw z₃ (F := F₁ + 2) (Q := Q) (N := N) (n := bs.length) (tm := tm) (gm := gm)
        (nm := nm) (x := xs) (D := D) (bs := bs) (l := a.get N :: acc)
        (by rw [z₃r, y₁fr]) (by rw [z₃r, y₁one]) (by rw [z₃r, y₁zero]) (by rw [z₃r, y₁beta])
        (by rw [z₃r, y₁half]) (by rw [z₃r, y₁q]) (by rw [em₃]; exact hreq₁) (by rw [z₃r, y₁nn])
        (by rw [em₃, z₃r, y₁pbs]; exact hys₁) (by rw [em₃, z₃r, y₁g6]; exact hS₁)
        (by rw [em₃, z₃r, hF₁]; exact hch₁)
        (by rw [List.length_cons, hlen, hbl]) rfl (by rw [z₃r, y₁i1, hbl])
        (fun y hy => le_instMax (g := fun y => y.L.length) hy)
        (fun y hy => le_instMax (g := fun y => setGens y.L) hy)
        (fun y hy => le_instMax (g := fun y => Keys.objSize (setEmb y)) hy)
        (hfit.of_le (by rw [hal, ite_eq_right hnx]; omega))
    refine WP.of_execWithin hy₄ ⟨by rw [htmE, ite_eq_right hnx]; omega, hY₄, by omega,
      by rw [hal, ite_eq_right hnx]; omega,
      fun c hc => by rw [hmem₄ c (by omega), em₃, y₁low c hc], fun r hr h₁ h₂ => ?_⟩
    rw [hkeep₄ r hr h₁ h₂, z₃r, y₁regs r hr h₁]

end Main

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
