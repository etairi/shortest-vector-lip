import ShortestVectorLIP.WordRAM.SW19.CoSetFinal4

/-!
# [SW19, Lemma 15] on the word RAM: the finals of the collections of CL_Set, part 5 (M9, W5)

The finals `final4` and `final5` of the collections of CL_Set on the word RAM
(`WordRAM/SW19/CoSetFinal4.lean`): after the last bundle answer, with the chain of all answers
`l` (most recent first), the outcome record of `setEqFin O x D bs l.reverse` (case `1 < s < t`,
`final4_exec`) and of `setNeFin O x D bs l.reverse` (case "some `A_{i,1}` differ", `final5_exec`).
It proves no numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace CollectResumeW

variable {O : MembershipOracle}

section Finals

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **The final of the case `1 < s < t` on the word RAM.** With the request `.set N x D` at `q`,
`N` in `nn`, the bundle instances at `pbs`, the cosets `Γ_b` at `g6`, the focus `A₁` at `g7`, the
chain of the answers `l` at `nch` (`|l| = |bs| = n` in `i1`), below the frontier `F`, and the bounds
`tm`, `gm`, `nm` on the bundle instances: the outcome record of `setEqFin O x D bs l.reverse`, within
`finTime4` instructions and `finAlloc4` cells. -/
theorem final4_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (40 + bkS C)) {F Q N n tm gm nm : ℕ}
    {x : SetInst N} {D : LCoset N} {bs : List (List (LCoset N × LCoset N))} {l : List (LCoset N)}
    (hF : z.regs frontier = F) (hone : z.regs one = 1) (hzero : z.regs zero = 0)
    (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hq : z.regs q = Q) (hreq : CoReqAt w z.mem Q (.set N x D) F) (hnn : z.regs nn = N)
    (hys : SetInstListAt w z.mem (z.regs pbs) (bs.map (eqBundleInst minOrbit x)) F)
    (hΓ : LCosetListAt w z.mem (z.regs g6) (bs.map (eqGamma minOrbit (liftRestr O) x)) F)
    (hA : VSetAt w z.mem (z.regs g7) (eqA1 minOrbit x) F)
    (hch : MatchChainAt w z.mem (z.regs nch) l F) (hll : l.length = n) (hbl : bs.length = n)
    (hi1 : z.regs i1 = n)
    (htm : ∀ y ∈ bs.map (eqBundleInst minOrbit x), y.L.length ≤ tm)
    (hgm : ∀ y ∈ bs.map (eqBundleInst minOrbit x), setGens y.L ≤ gm)
    (hnm : ∀ y ∈ bs.map (eqBundleInst minOrbit x), Keys.objSize (setEmb y) ≤ nm)
    (hfit : Fits w (F + finAlloc4 C N n tm gm nm)) :
    ∃ y, ExecWithin w (final4 C) z y (finTime4 C N n tm gm nm) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (setEqFin O x D bs l.reverse)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + finAlloc4 C N n tm gm nm ∧
      (∀ c < F, y.mem c = z.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 6 → r ≠ frontier → r ≠ res → y.regs r = z.regs r := by
  have hal : finAlloc4 C N n tm gm nm = preAlloc C N n tm gm nm + IterStepW.alloc := rfl
  have htmE : finTime4 C N n tm gm nm = preTime C N n tm gm nm + IterStepW.time + 30 := rfl
  have hQf := hreq.lt
  have hx : SetInstAt w z.mem (z.mem (Q + 2)) x F := hreq.field
  have hD : LCosetAt w z.mem (z.mem (Q + 3)) D F := hreq.coset
  obtain ⟨Xp, hXp⟩ : ∃ v, z.mem (Q + 1 + 1) = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, z.mem (Q + 1 + 1 + 1) = v := ⟨_, rfl⟩
  rw [show Q + 2 = Q + 1 + 1 by omega, hXp] at hx
  rw [show Q + 3 = Q + 1 + 1 + 1 by omega, hDp] at hD
  have hXf := hx.1
  have hC : VSetAt w z.mem (z.mem (Xp + 2)) x.C F := hx.2.2.2
  obtain ⟨Cp, hCp⟩ : ∃ v, z.mem (Xp + 1 + 1) = v := ⟨_, rfl⟩
  rw [show Xp + 2 = Xp + 1 + 1 by omega, hCp] at hC
  have f1 : Fits w (Q + 1 + 1 + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Xp + 1 + 1) := hfit.of_le (by omega)
  unfold final4
  wram_exec [hq, hone, hXp, hCp, hDp]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ pC → r ≠ pD → z₁.regs r = z.regs r := by
    intro r h₁ h₂ h₃; subst hz₁; wram_simp
  have z₁pC : z₁.regs pC = Cp := by subst hz₁; wram_simp
  have z₁pD : z₁.regs pD = Dp := by subst hz₁; wram_simp
  have hinsts : finInsts O (fun K => (⟨K, eqA1 minOrbit x, x.C⟩ : SetInst N))
      ((bs.map (eqBundleInst minOrbit x)).zip
        (l.reverse.zip (bs.map (eqGamma minOrbit (liftRestr O) x)))) =
      eqClassInstsOf O x bs l.reverse := (eqClassInstsOf_eq_finInsts O x bs l.reverse).symm
  obtain ⟨y₂, hy₂, harr₂, y₂pin, y₂hi, y₂low, y₂nn, y₂pD, y₂zero, y₂regs⟩ :=
    finPre_exec C hw z₁ (F := F) (n := n) (tm := tm) (gm := gm) (nm := nm) (Ya := z.regs pbs)
      (G6 := z.regs g6) (ys := bs.map (eqBundleInst minOrbit x)) (l := l)
      (ss := bs.map (eqGamma minOrbit (liftRestr O) x))
      (fun m q c f => LCosetAt w m q c f) (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf)
      (fun m q y f => SetInstAt w m q y f) (fun K => ⟨K, eqA1 minOrbit x, x.C⟩)
      (fun q B cl hm hFf hq2 h0 h1 h2 hB hBl hcells =>
        ⟨hq2, by rw [h0]; exact ⟨hB, hBl, hcells⟩,
          by rw [h1, z₁r g7 (by simp) (by simp) (by simp)]
             exact (hA.mono_mem fun c hc => by rw [hm c hc, em₁]).mono hFf,
          by rw [h2, z₁pC]; exact (hC.mono_mem fun c hc => by rw [hm c hc, em₁]).mono hFf⟩)
      (by rw [z₁r frontier (by simp) (by simp) (by simp), hF])
      (by rw [z₁r one (by simp) (by simp) (by simp), hone])
      (by rw [z₁r beta (by simp) (by simp) (by simp), hbeta])
      (by rw [z₁r half (by simp) (by simp) (by simp), hhalf])
      (by rw [z₁r nch (by simp) (by simp) (by simp), em₁]; exact hch) hll
      (by rw [z₁r i1 (by simp) (by simp) (by simp), hi1])
      (by rw [z₁r pbs (by simp) (by simp) (by simp)]) (by rw [em₁]; exact hys)
      (by rw [List.length_map, hbl])
      (by rw [z₁r g6 (by simp) (by simp) (by simp)]) (by rw [em₁]; exact hΓ)
      (by rw [List.length_map, hbl]) htm hgm hnm (hfit.of_le (by rw [hal]; omega))
  rw [hinsts] at harr₂
  obtain ⟨Pin, hPin⟩ : ∃ v, y₂.regs pin = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hPin, hF₂] at harr₂
  rw [hPin] at y₂pin
  rw [hF₂] at y₂hi
  have hF₂lo : F ≤ F₂ := by have := harr₂.1; omega
  have hs := IterStepW.set_hyps (O := O) (w := w) (eqClassInstsOf O x bs l.reverse) D
  obtain ⟨y₃, hy₃, hY₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ :=
    step_exec C 4 1 (by omega) (by omega) y₂ (N := N) (F := F₂) (Px := Pin) (Pd := Dp)
      (mk := setMk N) (xs := eqClassInstsOf O x bs l.reverse)
      (emb := .iterSet N (eqClassInstsOf O x bs l.reverse)) (Λ := D)
      (SetInstListAt w · · (eqClassInstsOf O x bs l.reverse) ·) (fun h hm => h.mono_mem hm)
      (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) hs.1 hs.2 hF₂
      (by rw [y₂nn, z₁r nn (by simp) (by simp) (by simp), hnn]) hPin harr₂
      (by rw [y₂zero, z₁r zero (by simp) (by simp) (by simp), hzero]) (by rw [y₂pD, z₁pD])
      ((hD.mono_mem fun c hc => by rw [y₂low c (by omega), em₁]).mono hF₂lo)
      (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₂ ?_
  refine WP.of_execWithin hy₃ ⟨by rw [htmE]; omega, hY₃, by omega, by rw [hal]; omega,
    fun c hc => by rw [hmem₃ c (by omega), y₂low c hc, em₁], fun r hr h₁ h₂ => ?_⟩
  rw [hkeep₃ r (by omega) h₁ h₂, y₂regs r hr h₁]
  refine z₁r r ?_ ?_ ?_ <;>
  · intro e; subst e; simp at hr

set_option maxHeartbeats 16000000 in
/-- **The final of the case "some `A_{i,1}` differ" on the word RAM.** With the request
`.set N x D` at `q`, `N` in `nn`, the bundle instances at `pbs`, the sets `S_b` at `g6`, the chain
of the answers `l` at `nch` (`|l| = |bs| = n` in `i1`), below the frontier `F`, and the bounds `tm`,
`gm`, `nm` on the bundle instances: the outcome record of `setNeFin O x D bs l.reverse`, within
`finTime5` instructions and `finAlloc5` cells. -/
theorem final5_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (40 + bkS C)) {F Q N n tm gm nm : ℕ}
    {x : SetInst N} {D : LCoset N} {bs : List (List (LCoset N × LCoset N))} {l : List (LCoset N)}
    (hF : z.regs frontier = F) (hone : z.regs one = 1) (hzero : z.regs zero = 0)
    (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hq : z.regs q = Q) (hreq : CoReqAt w z.mem Q (.set N x D) F) (hnn : z.regs nn = N)
    (hys : SetInstListAt w z.mem (z.regs pbs) (bs.map (neInst x)) F)
    (hS : VSetListAt w z.mem (z.regs g6) (bs.map fun b => minOrbit (firstPair b).2 x.A) F)
    (hch : MatchChainAt w z.mem (z.regs nch) l F) (hll : l.length = n) (hbl : bs.length = n)
    (hi1 : z.regs i1 = n)
    (htm : ∀ y ∈ bs.map (neInst x), y.L.length ≤ tm)
    (hgm : ∀ y ∈ bs.map (neInst x), setGens y.L ≤ gm)
    (hnm : ∀ y ∈ bs.map (neInst x), Keys.objSize (setEmb y) ≤ nm)
    (hfit : Fits w (F + finAlloc5 C N n tm gm nm)) :
    ∃ y, ExecWithin w (final5 C) z y (finTime5 C N n tm gm nm) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (setNeFin O x D bs l.reverse)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + finAlloc5 C N n tm gm nm ∧
      (∀ c < F, y.mem c = z.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 6 → r ≠ frontier → r ≠ res → y.regs r = z.regs r := by
  have hal : finAlloc5 C N n tm gm nm = N + 1 + preAlloc C N n tm gm nm + IterStepW.alloc := rfl
  have htmE : finTime5 C N n tm gm nm =
      N * 6 + 10 + preTime C N n tm gm nm + IterStepW.time + 30 := rfl
  have hQf := hreq.lt
  have hD : LCosetAt w z.mem (z.mem (Q + 3)) D F := hreq.coset
  obtain ⟨Dp, hDp⟩ : ∃ v, z.mem (Q + 1 + 1 + 1) = v := ⟨_, rfl⟩
  rw [show Q + 3 = Q + 1 + 1 + 1 by omega, hDp] at hD
  have f1 : Fits w (Q + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold final5
  wram_exec [hq, hone, hDp]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ pD → z₁.regs r = z.regs r := by
    intro r h₁ h₂; subst hz₁; wram_simp
  have z₁pD : z₁.regs pD = Dp := by subst hz₁; wram_simp
  -- the set of all vertices
  obtain ⟨y₂, hy₂, y₂g7, hV₂, y₂fr, y₂low, y₂regs⟩ :=
    univ_exec C z₁ (F := F) (N := N) (by rw [z₁r frontier (by simp) (by simp), hF])
      (by rw [z₁r nn (by simp) (by simp), hnn]) (by rw [z₁r one (by simp) (by simp), hone])
      (hfit.of_le (by rw [hal]; omega))
  have r₂ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ rr → r ≠ kk → r ≠ t → r ≠ g7 →
      r ≠ frontier → r ≠ pD → y₂.regs r = z.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [y₂regs r hr h₁ h₂ h₃ h₄ h₅, z₁r r h₃ h₆]
  have y₂z : ∀ c < F, y₂.mem c = z.mem c := fun c hc => by rw [y₂low c hc, em₁]
  have hinsts : finInsts O (fun K => (⟨K, Finset.univ⟩ : HyperInst N))
      ((bs.map (neInst x)).zip (l.reverse.zip (bs.map fun b => minOrbit (firstPair b).2 x.A))) =
      neHyperInstsOf O x bs l.reverse := (neHyperInstsOf_eq_finInsts O x bs l.reverse).symm
  obtain ⟨y₃, hy₃, harr₃, y₃pin, y₃hi, y₃low, y₃nn, y₃pD, y₃zero, y₃regs⟩ :=
    finPre_exec C hw y₂ (F := F + N + 1) (n := n) (tm := tm) (gm := gm) (nm := nm)
      (Ya := z.regs pbs) (G6 := z.regs g6) (ys := bs.map (neInst x)) (l := l)
      (ss := bs.map fun b => minOrbit (firstPair b).2 x.A)
      (fun m q A f => VSetAt w m q A f) (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf)
      (fun m q h f => HyperInstAt w m q h f) (fun K => ⟨K, Finset.univ⟩)
      (fun q B cl hm hFf hq2 h0 h1 h2 hB hBl hcells =>
        ⟨by omega, by rw [h0]; exact ⟨hB, hBl, hcells⟩,
          by rw [h1, y₂g7]; exact (hV₂.mono_mem fun c hc => hm c hc).mono hFf⟩)
      y₂fr
      (by rw [r₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      (by rw [r₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hbeta])
      (by rw [r₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hhalf])
      (by rw [r₂ nch (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact (hch.mono_mem y₂z).mono (by omega)) hll
      (by rw [r₂ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi1])
      (by rw [r₂ pbs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)])
      ((hys.mono_mem y₂z).mono (by omega)) (by rw [List.length_map, hbl])
      (by rw [r₂ g6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)])
      ((hS.mono_mem y₂z).mono (by omega)) (by rw [List.length_map, hbl]) htm hgm hnm
      (hfit.of_le (by rw [hal]; omega))
  rw [hinsts] at harr₃
  obtain ⟨Pin, hPin⟩ : ∃ v, y₃.regs pin = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hPin, hF₃] at harr₃
  rw [hPin] at y₃pin
  rw [hF₃] at y₃hi
  have hF₃lo : F + N + 1 ≤ F₃ := by have := harr₃.1; omega
  have hs := IterStepW.hyper_hyps (O := O) (w := w) (neHyperInstsOf O x bs l.reverse) D
  obtain ⟨y₄, hy₄, hY₄, hlo₄, hhi₄, hmem₄, hkeep₄⟩ :=
    step_exec C 3 2 (by omega) (by omega) y₃ (N := N) (F := F₃) (Px := Pin) (Pd := Dp)
      (mk := hyperMk N) (xs := neHyperInstsOf O x bs l.reverse)
      (emb := .iterHyper N (neHyperInstsOf O x bs l.reverse)) (Λ := D)
      (HyperInstListAt w · · (neHyperInstsOf O x bs l.reverse) ·) (fun h hm => h.mono_mem hm)
      (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) hs.1 hs.2 hF₃
      (by rw [y₃nn, r₂ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hnn]) hPin harr₃
      (by rw [y₃zero, r₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), hzero])
      (by rw [y₃pD, y₂regs pD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), z₁pD])
      ((hD.mono_mem fun c hc => by rw [y₃low c (by omega), y₂z c hc]).mono (by omega))
      (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₂ ?_
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  refine WP.of_execWithin hy₄ ⟨by rw [htmE]; omega, hY₄, by omega, by rw [hal]; omega,
    fun c hc => by rw [hmem₄ c (by omega), y₃low c (by omega), y₂z c hc], fun r hr h₁ h₂ => ?_⟩
  rw [hkeep₄ r (by omega) h₁ h₂, y₃regs r hr h₁]
  refine r₂ r (by omega) ?_ ?_ ?_ ?_ h₁ ?_ <;>
  · intro e; subst e; simp at hr

end Finals

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
