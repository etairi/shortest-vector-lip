import ShortestVectorLIP.WordRAM.KL90.RepW7
import ShortestVectorLIP.WordRAM.KL90.ActImagesW

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the last step on the primitive group

Word-RAM (Level W) refinement of the last step `KL90.finRep O T` of
`Algorithm/KL90/RepOracle.lean` on generators `T` of degree `p` (the images of the primitive
action): the order test, the natural-action search, and the action on the cosets of the subgroup
found, giving the degree and the images of the generators,
`finOut O T = ⟨(KL90.finRep O T).1, T.map (KL90.finRep O T).2⟩`. No result of the paper is proved
here.

## Level F

* `finOut O T`; `finOut_of_altDeg_none`, `finOut_of_pickIdx_none` (`⟨p, T⟩`),
  `finOut_eq_tail` (the induced action on the capped coset enumeration, which is exact since the
  index of the subgroup found is `t`: `altSub?_sound`, `length_cosetPts_le_relIndex`).

## Program

* `FinRepW C` (`32 + FB C` registers, `FB C = 32 + SearchW.KB C`; own registers below `32`;
  `AltDegW`, `SearchW`, `CosetPtsW` and `ActImagesW` (`elemActCode`, `cosetEqCode C`) in one bank at
  `32`): the order test (`tf`); if it fails, `⟨p, T⟩`; otherwise the search with `t = tf - 1`; if it
  fails, `⟨p, T⟩`; otherwise the coset points `Q` of the subgroup `H` found (`CosetPtsW`, fuel and
  cap `t`) and the images (`ActImagesW`), and `⟨|Q|, images⟩`. **`DegPermListAt` of `finOut O T`.**
  The costs of the two last calls are taken at their worst over the possible `|H| ≤ 2 p² + 2`,
  `t ≤ p + 2` and `|Q| ≤ max 1 ((p + 2) (|T| + 1))` (`env2`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section FinOutF

variable (O : MembershipOracle) {p : ℕ}

/-- **The output of the last step**: the degree and the images of the generators. -/
def finOut (T : List (Equiv.Perm (Fin p))) : (m : ℕ) × List (Equiv.Perm (Fin m)) :=
  ⟨(KL90.finRep O T).1, T.map (KL90.finRep O T).2⟩

/-- A returned degree of the order test is below the bound. -/
theorem lt_of_altDeg?_eq_some {s bound t : ℕ} (h : altDeg? s bound = some t) : t < bound := by
  rw [altDeg?_eq_find] at h
  exact List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- The last step without a degree: the identity. -/
theorem finOut_of_altDeg_none (T : List (Equiv.Perm (Fin p)))
    (h : altDeg? (PermGroup.order O T) (p + 3) = none) : finOut O T = ⟨p, T⟩ := by
  have hsub : altSub? O T = none := by
    unfold altSub?
    simp [h]
  have hfin : KL90.finRep O T = ⟨p, id⟩ := by
    unfold KL90.finRep
    simp [hsub]
  unfold finOut
  rw [hfin]
  show (⟨p, T.map id⟩ : (m : ℕ) × List (Equiv.Perm (Fin m))) = ⟨p, T⟩
  rw [List.map_id]

/-- The last step without a subgroup: the identity. -/
theorem finOut_of_pickIdx_none (T : List (Equiv.Perm (Fin p))) {t : ℕ}
    (h : altDeg? (PermGroup.order O T) (p + 3) = some t)
    (h' : pickIdx O (PermGroup.order O T) t
      (searchCands O T (PermGroup.order O T)) = none) : finOut O T = ⟨p, T⟩ := by
  have hsub : altSub? O T = none := by
    unfold altSub?
    simp [h, h']
  have hfin : KL90.finRep O T = ⟨p, id⟩ := by
    unfold KL90.finRep
    simp [hsub]
  unfold finOut
  rw [hfin]
  show (⟨p, T.map id⟩ : (m : ℕ) × List (Equiv.Perm (Fin m))) = ⟨p, T⟩
  rw [List.map_id]

/-- **The last step with a subgroup** `H` of index `t`: the action on the capped coset
enumeration (fuel and cap `t`), which is the coset enumeration. -/
theorem finOut_eq_tail (T : List (Equiv.Perm (Fin p))) {t : ℕ} {H : List (Equiv.Perm (Fin p))}
    (h : altDeg? (PermGroup.order O T) (p + 3) = some t)
    (h' : pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T)) = some H) :
    finOut O T = ⟨(cosetPtsCap O T H t).length, T.map fun g =>
      KL90.permOfFn (inducedFunA (fun g x => g * x) (cosetRel O H) (cosetPtsCap O T H t) g)⟩ := by
  have hsub : altSub? O T = some (t, H) := by
    unfold altSub?
    simp [h, h']
  have hidx := (altSub?_sound hsub).2.2.2
  have hlen := length_cosetPts_le_relIndex (O := O) T H t
  rw [hidx] at hlen
  unfold cosetPts at hlen
  rw [length_orbitPts] at hlen
  have hcap := cosetPtsCap_eq O hlen
  have hfin : KL90.finRep O T = ⟨(cosetPts O T H t).length,
      inducedPerm (cosetRel O H) (cosetPts O T H t)⟩ := by
    unfold KL90.finRep
    simp [hsub]
  unfold finOut
  rw [hfin, hcap, map_inducedFunA_eq (fun g x => g * x) (fun _ _ => rfl)]
  rfl

/-- A subgroup found by the search has at most `2 p² + 2` generators. -/
theorem length_le_of_pickIdx_eq_some (T : List (Equiv.Perm (Fin p))) {s t : ℕ}
    {H : List (Equiv.Perm (Fin p))} (h : pickIdx O s t (searchCands O T s) = some H) :
    H.length ≤ p * p + p * p + 2 := by
  rw [pickIdx_eq_find?_range, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact length_getD_searchCands_le O T s k (List.mem_range.1 (List.mem_of_find?_eq_some hk))

end FinOutF

/-! ### `FinRepW` -/

namespace FinRepW

variable {O : MembershipOracle}

/-- The largest value of `g i j` over `i < n`, `j < m`. -/
def env2 (n m : ℕ) (g : ℕ → ℕ → ℕ) : ℕ :=
  (Finset.range n).sup fun i => (Finset.range m).sup fun j => g i j

theorem le_env2 {n m i j : ℕ} (g : ℕ → ℕ → ℕ) (hi : i < n) (hj : j < m) : g i j ≤ env2 n m g :=
  le_trans (Finset.le_sup (f := fun j => g i j) (Finset.mem_range.2 hj))
    (Finset.le_sup (f := fun i => (Finset.range m).sup fun j => g i j) (Finset.mem_range.2 hi))

/-- The size of the shared bank: the layout of `SearchW`. -/
abbrev FB (C : MembershipCode O) : ℕ := 32 + SearchW.KB C

/-- The shared bank: register `j` is register `32 + j`. -/
def yb (C : MembershipCode O) {k : ℕ} (hk : k ≤ FB C) (j : Fin k) : Fin (32 + FB C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem yb_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ FB C) : (yb C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [yb] at this; exact Fin.ext (by omega)

theorem yb_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ FB C) (j : Fin k) (i : Fin (32 + FB C))
    (hi : i.val < 32) : yb C hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [yb] at this; omega

theorem leA (C : MembershipCode O) : 48 + AltDegW.K C ≤ FB C := by unfold FB SearchW.KB; omega

theorem leS (C : MembershipCode O) : 32 + SearchW.KB C ≤ FB C := le_rfl

theorem leC (C : MembershipCode O) : 16 + CosetPtsW.bk C ≤ FB C := by
  have h : ActOrbitW.bk elemActCode (cosetEqCode C) = max 15 (44 + C.r) := rfl
  unfold FB SearchW.KB AltDegW.K OrderW.bk CosetPtsW.bk CosetPtsW.ob
  omega

theorem leI (C : MembershipCode O) : 48 + ActOrbitW.bk elemActCode (cosetEqCode C) ≤ FB C := by
  have h : ActOrbitW.bk elemActCode (cosetEqCode C) = max 15 (44 + C.r) := rfl
  unfold FB SearchW.KB AltDegW.K OrderW.bk
  omega

/-- `AltDegW` in the bank. -/
abbrev ab (C : MembershipCode O) : Fin (48 + AltDegW.K C) → Fin (32 + FB C) := yb C (leA C)
/-- `SearchW` in the bank. -/
abbrev sb (C : MembershipCode O) : Fin (32 + SearchW.KB C) → Fin (32 + FB C) := yb C (leS C)
/-- `CosetPtsW` in the bank. -/
abbrev cb (C : MembershipCode O) : Fin (16 + CosetPtsW.bk C) → Fin (32 + FB C) := yb C (leC C)
/-- `ActImagesW` in the bank. -/
abbrev ib (C : MembershipCode O) :
    Fin (48 + ActOrbitW.bk elemActCode (cosetEqCode C)) → Fin (32 + FB C) := yb C (leI C)

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `T` (`PermListAt`; preserved). -/
abbrev pT : Fin (32 + FB C) := ⟨0, by omega⟩
/-- Input: the degree `p` (preserved). -/
abbrev nn : Fin (32 + FB C) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + FB C) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + FB C) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + FB C) := ⟨4, by omega⟩
/-- Output: the address of the degree and the images (`DegPermListAt`). -/
abbrev res : Fin (32 + FB C) := ⟨5, by omega⟩
/-- `optCode` of the degree of the order test. -/
abbrev tf : Fin (32 + FB C) := ⟨6, by omega⟩
/-- The address of the block of the order. -/
abbrev pQs : Fin (32 + FB C) := ⟨7, by omega⟩
/-- The degree `t`. -/
abbrev tt : Fin (32 + FB C) := ⟨8, by omega⟩
/-- `1` if the search found a subgroup. -/
abbrev fnd : Fin (32 + FB C) := ⟨9, by omega⟩
/-- The address of the subgroup found. -/
abbrev pH : Fin (32 + FB C) := ⟨10, by omega⟩
/-- The address of the coset points. -/
abbrev pQ : Fin (32 + FB C) := ⟨11, by omega⟩
/-- The address of the images. -/
abbrev pI : Fin (32 + FB C) := ⟨12, by omega⟩
/-- The number of coset points. -/
abbrev dg : Fin (32 + FB C) := ⟨13, by omega⟩
/-- Address scratch. -/
abbrev a : Fin (32 + FB C) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + FB C) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + FB C) := ⟨16, by omega⟩

/-- Bank register `IsAltTestW.pX`. -/
abbrev aX : Fin (32 + FB C) := ⟨32, by unfold FB SearchW.KB; omega⟩
/-- Bank register `IsAltTestW.nn`. -/
abbrev aN : Fin (32 + FB C) := ⟨34, by unfold FB SearchW.KB; omega⟩
/-- Bank register `IsAltTestW.beta`. -/
abbrev aB : Fin (32 + FB C) := ⟨35, by unfold FB SearchW.KB; omega⟩
/-- Bank register `IsAltTestW.half`. -/
abbrev aH : Fin (32 + FB C) := ⟨36, by unfold FB SearchW.KB; omega⟩
/-- Bank register `IsAltTestW.frontier`. -/
abbrev aF : Fin (32 + FB C) := ⟨37, by unfold FB SearchW.KB; omega⟩
/-- Bank register `IsAltTestW.pQ`. -/
abbrev aQ : Fin (32 + FB C) := ⟨42, by unfold FB SearchW.KB; omega⟩
/-- Bank register `AltDegW.tf`. -/
abbrev aTf : Fin (32 + FB C) := ⟨79, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.pT`. -/
abbrev sT : Fin (32 + FB C) := ⟨32, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.nn`. -/
abbrev sN : Fin (32 + FB C) := ⟨33, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.pS`. -/
abbrev sS : Fin (32 + FB C) := ⟨34, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.tt`. -/
abbrev sTt : Fin (32 + FB C) := ⟨35, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.beta`. -/
abbrev sB : Fin (32 + FB C) := ⟨36, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.half`. -/
abbrev sH : Fin (32 + FB C) := ⟨37, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.frontier`. -/
abbrev sF : Fin (32 + FB C) := ⟨38, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.fnd`. -/
abbrev sFnd : Fin (32 + FB C) := ⟨39, by unfold FB SearchW.KB; omega⟩
/-- Bank register `SearchW.res`. -/
abbrev sRes : Fin (32 + FB C) := ⟨40, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.pS`. -/
abbrev oS : Fin (32 + FB C) := ⟨32, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.pH`. -/
abbrev oH : Fin (32 + FB C) := ⟨33, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.nn`. -/
abbrev oN : Fin (32 + FB C) := ⟨34, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.kf`. -/
abbrev oK : Fin (32 + FB C) := ⟨35, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.beta`. -/
abbrev oB : Fin (32 + FB C) := ⟨36, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.half`. -/
abbrev oHf : Fin (32 + FB C) := ⟨37, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.frontier`. -/
abbrev oF : Fin (32 + FB C) := ⟨38, by unfold FB SearchW.KB; omega⟩
/-- Bank register `CosetPtsW.res`. -/
abbrev oRes : Fin (32 + FB C) := ⟨39, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.pS`. -/
abbrev gS : Fin (32 + FB C) := ⟨32, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.pP`. -/
abbrev gP : Fin (32 + FB C) := ⟨33, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.pc`. -/
abbrev gC : Fin (32 + FB C) := ⟨34, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.nn`. -/
abbrev gN : Fin (32 + FB C) := ⟨35, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.beta`. -/
abbrev gB : Fin (32 + FB C) := ⟨36, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.half`. -/
abbrev gH : Fin (32 + FB C) := ⟨37, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.frontier`. -/
abbrev gF : Fin (32 + FB C) := ⟨38, by unfold FB SearchW.KB; omega⟩
/-- Bank register `ActImagesW.res`. -/
abbrev gRes : Fin (32 + FB C) := ⟨39, by unfold FB SearchW.KB; omega⟩

end Regs

/-- `AltDegW` in its bank. -/
def altCode (C : MembershipCode O) : Code .standard (32 + FB C) := (AltDegW.program C).rename (ab C)

/-- `SearchW` in its bank. -/
def searchCode (C : MembershipCode O) : Code .standard (32 + FB C) :=
  (SearchW.program C).rename (sb C)

/-- `CosetPtsW` in its bank. -/
def cosetCode (C : MembershipCode O) : Code .standard (32 + FB C) :=
  (CosetPtsW.program C).rename (cb C)

/-- `ActImagesW` (left multiplication, same coset) in its bank. -/
def imgCode (C : MembershipCode O) : Code .standard (32 + FB C) :=
  (ActImagesW.program elemActCode (cosetEqCode C)).rename (ib C)

/-- The order test (`tf`, the block of the order at `pQs`). -/
def headCode (C : MembershipCode O) : Code .standard (32 + FB C) := ram[
  one ← #1; zero ← #0; aX ← pT; aN ← nn; aB ← beta; aH ← half; aF ← frontier; ⟪altCode C⟫;
  tf ← aTf; pQs ← aQ; frontier ← aF ]

/-- The output `⟨p, T⟩`. -/
def outCode (C : MembershipCode O) : Code .standard (32 + FB C) := ram[
  res ← frontier; *res ← nn; a ← res + one; *a ← pT; frontier ← a + one ]

/-- The search with `t = tf - 1` (`fnd`, the subgroup at `pH`). -/
def searchPart (C : MembershipCode O) : Code .standard (32 + FB C) := ram[
  tt ← tf - one; sT ← pT; sN ← nn; sS ← pQs; sTt ← tt; sB ← beta; sH ← half; sF ← frontier;
  ⟪searchCode C⟫; fnd ← sFnd; pH ← sRes; frontier ← sF ]

/-- The coset points of the subgroup found, the images, and the output `⟨|Q|, images⟩`. -/
def tailCode (C : MembershipCode O) : Code .standard (32 + FB C) := ram[
  oS ← pT; oH ← pH; oN ← nn; oK ← tt; oB ← beta; oHf ← half; oF ← frontier; ⟪cosetCode C⟫;
  pQ ← oRes; frontier ← oF;
  gS ← pT; gP ← pQ; gC ← pH; gN ← nn; gB ← beta; gH ← half; gF ← frontier; ⟪imgCode C⟫;
  pI ← gRes; frontier ← gF;
  dg ← *pQ; res ← frontier; *res ← dg; a ← res + one; *a ← pI; frontier ← a + one ]

/-- **The last step** (`finOut O T`). -/
def program (C : MembershipCode O) : Code .standard (32 + FB C) := ram[
  ⟪headCode C⟫;
  if tf = zero then [ ⟪outCode C⟫ ] else [
    ⟪searchPart C⟫; if fnd = zero then [ ⟪outCode C⟫ ] else [ ⟪tailCode C⟫ ] ] ]

/-! #### Costs -/

/-- The worst instruction bound of the coset points (`|H| ≤ 2 p² + 2`, `t ≤ p + 2`). -/
def cosetT (C : MembershipCode O) (p a : ℕ) : ℕ :=
  env2 (p * p + p * p + 3) (p + 3) fun h K => CosetPtsW.time C p a h K

/-- The worst cells of the coset points. -/
def cosetA (C : MembershipCode O) (p a : ℕ) : ℕ :=
  env2 (p * p + p * p + 3) (p + 3) fun h K => CosetPtsW.alloc C p a h K

/-- The bound on the number of coset points, plus one. -/
def mB (p a : ℕ) : ℕ := max 1 ((p + 2) * (a + 1)) + 1

/-- The worst instruction bound of the images (`|H| ≤ 2 p² + 2`, `|Q| < mB p a`). -/
def imgT (C : MembershipCode O) (p a : ℕ) : ℕ :=
  env2 (p * p + p * p + 3) (mB p a) fun h m => ActImagesW.time elemActCode (cosetEqCode C) p a m h 0

/-- The worst cells of the images. -/
def imgA (C : MembershipCode O) (p a : ℕ) : ℕ :=
  env2 (p * p + p * p + 3) (mB p a) fun h m =>
    ActImagesW.alloc elemActCode (cosetEqCode C) p a m h 0

/-- **The instruction bound** for degree `p` and `a` generators. -/
def time (C : MembershipCode O) (p a : ℕ) : ℕ :=
  AltDegW.time C p a + SearchW.time C p a + cosetT C p a + imgT C p a + 100

/-- **The cells used** for degree `p` and `a` generators. -/
def alloc (C : MembershipCode O) (p a : ℕ) : ℕ :=
  AltDegW.alloc C p a + SearchW.alloc C p a + cosetA C p a + imgA C p a + p + 10

/-! #### The pieces -/

set_option maxHeartbeats 4000000 in
/-- **The order test**: `tf = optCode (altDeg? |⟨T⟩| (p + 3))`, the block of `|⟨T⟩|` at `pQs`. -/
theorem head_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + FB C)) {p f : ℕ}
    {T : List (Equiv.Perm (Fin p))} (hf : x.regs frontier = f) (hn : x.regs nn = p)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hfit : Fits w (f + AltDegW.alloc C p T.length)) :
    ∃ y, ExecWithin w (headCode C) x y (AltDegW.time C p T.length + 20) ∧
      y.regs tf = optCode (altDeg? (PermGroup.order O T) (p + 3)) ∧
      Holds w y.mem (y.regs pQs) (PermGroup.order O T) ∧
      blockEnd w (y.regs pQs) (PermGroup.order O T) ≤ y.regs frontier ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + AltDegW.alloc C p T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      ∀ q : Fin (32 + FB C), q.val < 4 → y.regs q = x.regs q := by
  have f1 : Fits w 1 := fits_one (by omega)
  have f0 : Fits w 0 := fits_zero w
  unfold headCode
  wram_exec [hf, hn, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (AltDegW.exec C hw (y₁.comap (ab C)) (N := p) (f := f) (T := T)
      (by show y₁.regs aF = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs aN = p; subst hy₁; wram_simp [hn])
      (by show y₁.regs aB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs aH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs aX) T f; subst hy₁; wram_simp; exact hT)
      hfit)
    renamed (yb_injective C _) with y₂ ⟨⟨htf₂, hQ₂, hQe₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + FB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => yb_ne C _ j q hq
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs aQ = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs aF = v := ⟨_, rfl⟩
  have htf₂' : y₂.regs aTf = optCode (altDeg? (PermGroup.order O T) (p + 3)) := htf₂
  have hQ₂' : Holds w y₂.mem R (PermGroup.order O T) := by rw [← hR]; exact hQ₂
  have hQe₂' : blockEnd w R (PermGroup.order O T) ≤ F₂ := by rw [← hR, ← hF₂]; exact hQe₂
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + AltDegW.alloc C p T.length := by rw [← hF₂]; exact hhi₂
  wram_exec [htf₂', hR, hF₂]
  refine ⟨by wram_simp, by wram_simp; exact hQ₂', by wram_simp; exact hQe₂',
    by wram_simp; exact hlo₂', by wram_simp; exact hhi₂',
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], ?_, ?_, fun q hq => ?_⟩
  · wram_simp; rw [k₂ one (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  · have e1 : q ≠ tf := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have e2 : q ≠ pQs := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have e3 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e4 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
    have e5 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have b0 : q ≠ aX := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ aN := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b2 : q ≠ aB := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b3 : q ≠ aH := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b4 : q ≠ aF := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    wram_simp
    rw [k₂ q (by omega)]; subst hy₁; wram_simp

set_option maxHeartbeats 1000000 in
/-- **The output `⟨p, T⟩`** (two cells at the frontier). -/
theorem out_exec (C : MembershipCode O) {w : ℕ} (x : Data (32 + FB C)) {p F : ℕ}
    {T : List (Equiv.Perm (Fin p))} (hF : x.regs frontier = F) (hn : x.regs nn = p)
    (h1 : x.regs one = 1) (hT : PermListAt w x.mem (x.regs pT) T F) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (outCode C) x y 10 ∧
      DegPermListAt w y.mem (y.regs res) ⟨p, T⟩ (y.regs frontier) ∧ y.regs frontier = F + 2 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + FB C), q.val ≠ 4 → q.val ≠ 5 → q.val ≠ 14 → y.regs q = x.regs q := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have hTF := hT.1
  unfold outCode
  wram_exec [hF, hn, h1]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp, fun a ha => by wram_simp,
    fun q h4 h5 h14 => ?_⟩
  · wram_simp
    refine (hT.mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · have e1 : q ≠ frontier := Fin.ne_of_val_ne h4
    have e2 : q ≠ res := Fin.ne_of_val_ne h5
    have e3 : q ≠ a := Fin.ne_of_val_ne h14
    wram_simp

set_option maxHeartbeats 4000000 in
/-- **The search** with `t = tf - 1`. -/
theorem search_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + FB C))
    {p F t : ℕ} {T : List (Equiv.Perm (Fin p))} (hF : y.regs frontier = F) (hn : y.regs nn = p)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (h1 : y.regs one = 1)
    (htf : y.regs tf = t + 1) (hT : PermListAt w y.mem (y.regs pT) T F)
    (hs : Holds w y.mem (y.regs pQs) (PermGroup.order O T))
    (hse : blockEnd w (y.regs pQs) (PermGroup.order O T) ≤ F) (htw : Fits w t)
    (hfit : Fits w (F + SearchW.alloc C p T.length)) :
    ∃ z, ExecWithin w (searchPart C) y z (SearchW.time C p T.length + 20) ∧ z.regs tt = t ∧
      z.regs fnd = (if (pickIdx O (PermGroup.order O T) t
        (searchCands O T (PermGroup.order O T))).isSome then 1 else 0) ∧
      (∀ H, pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T)) = some H →
        PermListAt w z.mem (z.regs pH) H (z.regs frontier)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + SearchW.alloc C p T.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + FB C), q.val < 32 → q.val ≠ 4 → q.val ≠ 8 → q.val ≠ 9 → q.val ≠ 10 →
        z.regs q = y.regs q := by
  unfold searchPart
  wram_exec [htf, h1, hF, hn, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have y₁S : y₁.regs sS = y.regs pQs := by subst hy₁; wram_simp
  wram_call (SearchW.exec C hw (y₁.comap (sb C)) (p := p) (f := F) (t := t) (T := T)
      (by show y₁.regs sF = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs sN = p; subst hy₁; wram_simp [hn])
      (by show y₁.regs sB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs sH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs sT) T F; subst hy₁; wram_simp; exact hT)
      (by show Holds w y₁.mem (y₁.regs sS) _; rw [y₁S, em₁]; exact hs)
      (by show blockEnd w (y₁.regs sS) _ ≤ F; rw [y₁S]; exact hse)
      (by show y₁.regs sTt = t; subst hy₁; wram_simp [htf])
      htw hfit)
    renamed (yb_injective C _) with y₂ ⟨⟨hfnd₂, hres₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + FB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => yb_ne C _ j q hq
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs sRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs sF = v := ⟨_, rfl⟩
  have hfnd₂' : y₂.regs sFnd = (if (pickIdx O (PermGroup.order O T) t
      (searchCands O T (PermGroup.order O T))).isSome then 1 else 0) := hfnd₂
  have hres₂' : ∀ H, pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T)) =
      some H → PermListAt w y₂.mem R H F₂ := fun H hH => by
    rw [← hR, ← hF₂]; exact hres₂ H hH
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + SearchW.alloc C p T.length := by rw [← hF₂]; exact hhi₂
  wram_exec [hfnd₂', hR, hF₂]
  refine ⟨?_, by wram_simp, fun H hH => by wram_simp; exact hres₂' H hH,
    by wram_simp; exact hlo₂', by wram_simp; exact hhi₂',
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun q hq h4 h8 h9 h10 => ?_⟩
  · wram_simp; rw [k₂ tt (by simp)]; subst hy₁; wram_simp
  · have e1 : q ≠ frontier := Fin.ne_of_val_ne h4
    have e2 : q ≠ tt := Fin.ne_of_val_ne h8
    have e3 : q ≠ fnd := Fin.ne_of_val_ne h9
    have e4 : q ≠ pH := Fin.ne_of_val_ne h10
    have b0 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ sN := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ sTt := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ sB := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b5 : q ≠ sH := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have b6 : q ≠ sF := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The coset points and the images** of the subgroup `H` found (fuel and cap `t`), and the
output `⟨|Q|, images⟩`. -/
theorem tail_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + FB C))
    {p F t : ℕ} {T H : List (Equiv.Perm (Fin p))} (hF : y.regs frontier = F)
    (hn : y.regs nn = p) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (h1 : y.regs one = 1) (htt : y.regs tt = t) (ht : t < p + 3)
    (hT : PermListAt w y.mem (y.regs pT) T F) (hH : PermListAt w y.mem (y.regs pH) H F)
    (hHl : H.length < p * p + p * p + 3)
    (hfit : Fits w (F + cosetA C p T.length + imgA C p T.length + 2)) :
    ∃ z, ExecWithin w (tailCode C) y z (cosetT C p T.length + imgT C p T.length + 40) ∧
      DegPermListAt w z.mem (z.regs res) ⟨(cosetPtsCap O T H t).length, T.map fun g =>
        KL90.permOfFn (inducedFunA (fun g x => g * x) (cosetRel O H) (cosetPtsCap O T H t) g)⟩
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + cosetA C p T.length + imgA C p T.length + 2 ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + FB C), q.val < 4 → z.regs q = y.regs q := by
  set Q := cosetPtsCap O T H t with hQdef
  have hCT : CosetPtsW.time C p T.length H.length t ≤ cosetT C p T.length :=
    le_env2 (fun h K => CosetPtsW.time C p T.length h K) hHl ht
  have hCA : CosetPtsW.alloc C p T.length H.length t ≤ cosetA C p T.length :=
    le_env2 (fun h K => CosetPtsW.alloc C p T.length h K) hHl ht
  have hQl : Q.length < mB p T.length := by
    have h₁ := length_cosetPtsCap_le O T H t
    rw [← hQdef] at h₁
    have h₂ : t * (T.length + 1) ≤ (p + 2) * (T.length + 1) := Nat.mul_le_mul_right _ (by omega)
    unfold mB
    omega
  have hIT : ActImagesW.time elemActCode (cosetEqCode C) p T.length Q.length H.length 0 ≤
      imgT C p T.length :=
    le_env2 (fun h m => ActImagesW.time elemActCode (cosetEqCode C) p T.length m h 0) hHl hQl
  have hIA : ActImagesW.alloc elemActCode (cosetEqCode C) p T.length Q.length H.length 0 ≤
      imgA C p T.length :=
    le_env2 (fun h m => ActImagesW.alloc elemActCode (cosetEqCode C) p T.length m h 0) hHl hQl
  have hcs : permListRep.size H = H.length := rfl
  unfold tailCode
  wram_exec [hF, hn, hbeta, hhalf, htt]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (CosetPtsW.exec C hw (y₁.comap (cb C)) (N := p) (f := F) (K := t) (S := T) (H := H)
      (by show y₁.regs oF = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs oN = p; subst hy₁; wram_simp [hn])
      (by show y₁.regs oK = t; subst hy₁; wram_simp [htt])
      (by show y₁.regs oB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs oHf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs oS) T F; subst hy₁; wram_simp; exact hT)
      (by show PermListAt w y₁.mem (y₁.regs oH) H F; subst hy₁; wram_simp; exact hH)
      (hfit.of_le (by omega)))
    renamed (yb_injective C _) with y₂ ⟨⟨hQ₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + FB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => yb_ne C _ j q hq
  obtain ⟨RQ, hRQ⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oF = v := ⟨_, rfl⟩
  have hQ₂' : PermListAt w y₂.mem RQ Q F₂ := by rw [← hRQ, ← hF₂]; exact hQ₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + CosetPtsW.alloc C p T.length H.length t := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have own₂ : ∀ q : Fin (32 + FB C), q.val < 32 → y₂.regs q = y.regs q := by
    intro q hq
    rw [k₂ q hq]
    have b0 : q ≠ oS := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ oH := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ oN := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ oK := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ oB := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b5 : q ≠ oHf := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have b6 : q ≠ oF := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    subst hy₁; wram_simp
  have y₂pT : y₂.regs pT = y.regs pT := by rw [k₂ pT (by simp)]; subst hy₁; wram_simp
  have y₂nn : y₂.regs nn = p := by rw [own₂ nn (by simp), hn]
  have y₂beta : y₂.regs beta = radix w := by rw [own₂ beta (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [own₂ half (by simp), hhalf]
  have y₂pH : y₂.regs pH = y.regs pH := own₂ pH (by simp)
  have y₂one : y₂.regs one = 1 := by rw [own₂ one (by simp), h1]
  have hT₂ : PermListAt w y₂.mem (y.regs pT) T F₂ := (hT.mono_mem m₂).mono hlo₂'
  have hH₂ : PermListAt w y₂.mem (y.regs pH) H F₂ := (hH.mono_mem m₂).mono hlo₂'
  wram_exec [hRQ, hF₂, y₂pT, y₂nn, y₂beta, y₂half, y₂pH]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (ActImagesW.exec elemActCode (cosetEqCode C) hw (y₃.comap (ib C)) (N := p) (f := F₂)
      (S := T) (c := H) (pts := Q) (s := 0)
      (by show y₃.regs gF = F₂; subst hy₃; wram_simp)
      (by show y₃.regs gN = p; subst hy₃; wram_simp)
      (by show y₃.regs gB = radix w; subst hy₃; wram_simp)
      (by show y₃.regs gH = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs gS) T F₂; rw [em₃]; subst hy₃; wram_simp; exact hT₂)
      (by show PermListAt w y₃.mem (y₃.regs gP) Q F₂; rw [em₃]; subst hy₃; wram_simp; exact hQ₂')
      (by show PermListAt w y₃.mem (y₃.regs gC) H F₂; rw [em₃]; subst hy₃; wram_simp; exact hH₂)
      (fun _ _ => rfl) (hfit.of_le (by rw [hcs]; omega)))
    renamed (yb_injective C _) with y₄ ⟨⟨hres₄, hI₄, hfr₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (32 + FB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => yb_ne C _ j q hq
  have hres₄' : y₄.regs gRes = F₂ := hres₄
  have hfr₄' : y₄.regs gF = F₂ + 1 + T.length + T.length * (3 * Q.length + 2) := hfr₄
  have hI₄' : PermListAt w y₄.mem F₂ (T.map fun g =>
      KL90.permOfFn (inducedFunA (fun g x => g * x) (cosetRel O H) Q g))
      (F₂ + 1 + T.length + T.length * (3 * Q.length + 2)) := by rw [← hfr₄']; exact hI₄
  have y₄pQ : y₄.regs pQ = RQ := by rw [k₄ pQ (by simp)]; subst hy₃; wram_simp
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp)]; subst hy₃; wram_simp; exact y₂one
  have hQlen : y₄.mem RQ = Q.length := by
    rw [hmem₄ RQ (by have := hQ₂'.1; omega), em₃]; exact hQ₂'.2.1
  have hIA' : ActImagesW.alloc elemActCode (cosetEqCode C) p T.length Q.length H.length 0 =
      1 + T.length + T.length * (3 * Q.length + 2) +
        elemActCode.time p 0 + (cosetEqCode C).time p H.length (0 + 0) := rfl
  have f1 : Fits w (F₂ + 1 + T.length + T.length * (3 * Q.length + 2) + 1) :=
    hfit.of_le (by omega)
  have f2 : Fits w (F₂ + 1 + T.length + T.length * (3 * Q.length + 2) + 1 + 1) :=
    hfit.of_le (by omega)
  have hIT' : ActImagesW.time elemActCode (cosetEqCode C) p T.length Q.length
      (permListRep.size H) 0 ≤ imgT C p T.length := by rw [hcs]; exact hIT
  wram_exec [hres₄', hfr₄', y₄pQ, hQlen, y₄one]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun q hq => ?_⟩
  · wram_simp
    refine (hI₄'.mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp
    rw [hmem₄ a (by omega), em₃, m₂ a ha]
  · have e1 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e2 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    have e3 : q ≠ a := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
    have e4 : q ≠ dg := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
    have e5 : q ≠ pI := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    have e6 : q ≠ pQ := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have b0 : q ≠ gS := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ gP := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ gC := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ gN := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ gB := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b5 : q ≠ gH := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have b6 : q ≠ gF := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    wram_simp
    rw [k₄ q (by omega)]; subst hy₃; wram_simp
    exact own₂ q (by omega)

/-! #### The last step -/

set_option maxHeartbeats 8000000 in
/-- **The last step on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
generators `T` of degree `p` at `pT` (`PermListAt`) below the frontier `f`, `p` in `nn`, and
`f + alloc C p |T|` fitting a word, the program leaves in `res` the address of `finOut O T`
(`DegPermListAt`), within `time C p |T|` instructions. The frontier ends in
`[f, f + alloc C p |T|]`; memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + FB C)) {p f : ℕ}
    {T : List (Equiv.Perm (Fin p))} (hf : x.regs frontier = f) (hn : x.regs nn = p)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hfit : Fits w (f + alloc C p T.length)) :
    ∃ y, ExecWithin w (program C) x y (time C p T.length) ∧
      DegPermListAt w y.mem (y.regs res) (finOut O T) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C p T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + FB C), q.val < 4 → y.regs q = x.regs q := by
  have hal : alloc C p T.length = AltDegW.alloc C p T.length + SearchW.alloc C p T.length +
      cosetA C p T.length + imgA C p T.length + p + 10 := rfl
  have htm : time C p T.length = AltDegW.time C p T.length + SearchW.time C p T.length +
      cosetT C p T.length + imgT C p T.length + 100 := rfl
  obtain ⟨y₁, h₁, htf₁, hQ₁, hQe₁, hlo₁, hhi₁, hmem₁, h1₁, h0₁, hkeep₁⟩ :=
    head_exec C hw x hf hn hbeta hhalf hT (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hQe₁ hlo₁ hhi₁
  have y₁nn : y₁.regs nn = p := (hkeep₁ nn (by simp)).trans hn
  have y₁beta : y₁.regs beta = radix w := (hkeep₁ beta (by simp)).trans hbeta
  have y₁half : y₁.regs half = w / 2 := (hkeep₁ half (by simp)).trans hhalf
  have y₁pT : y₁.regs pT = x.regs pT := hkeep₁ pT (by simp)
  have hT₁ : PermListAt w y₁.mem (y₁.regs pT) T F₁ := by
    rw [y₁pT]; exact (hT.mono_mem hmem₁).mono hlo₁
  unfold program
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin h₁ ?_)
  rcases hd : altDeg? (PermGroup.order O T) (p + 3) with _ | t
  · -- no degree: `⟨p, T⟩`
    have htf0 : y₁.regs tf = 0 := by simp [htf₁, hd, optCode]
    obtain ⟨y₂, h₂, hout₂, hfr₂, hmem₂, hkeep₂⟩ := out_exec C y₁ hF₁ y₁nn h1₁ hT₁
      (hfit.of_le (by rw [hal]; omega))
    refine WP.branch_eq htf0 h0₁ (fun _ => WP.of_execWithin h₂ ?_) (fun h => absurd rfl h)
    refine ⟨by rw [htm]; omega, by rw [finOut_of_altDeg_none O T hd]; exact hout₂,
      by omega, by rw [hal]; omega, fun a ha => by rw [hmem₂ a (by omega), hmem₁ a ha],
      fun q hq => ?_⟩
    rw [hkeep₂ q (by omega) (by omega) (by omega), hkeep₁ q hq]
  · have htf1 : y₁.regs tf = t + 1 := by simp [htf₁, hd, optCode]
    have htlt : t < p + 3 := lt_of_altDeg?_eq_some hd
    obtain ⟨y₂, h₂, htt₂, hfnd₂, hres₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ := search_exec C hw y₁ hF₁ y₁nn
      y₁beta y₁half h1₁ htf1 hT₁ hQ₁ hQe₁ (hfit.of_le (by rw [hal]; omega))
      (hfit.of_le (by rw [hal]; omega))
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂] at hres₂ hlo₂ hhi₂
    have kp₂ : ∀ q : Fin (32 + FB C), q.val < 32 → q.val ≠ 4 → q.val ≠ 8 → q.val ≠ 9 →
        q.val ≠ 10 → y₂.regs q = y₁.regs q := hkeep₂
    have y₂nn : y₂.regs nn = p := by
      rw [kp₂ nn (by simp) (by simp) (by simp) (by simp) (by simp), y₁nn]
    have y₂one : y₂.regs one = 1 := by
      rw [kp₂ one (by simp) (by simp) (by simp) (by simp) (by simp), h1₁]
    have y₂zero : y₂.regs zero = 0 := by
      rw [kp₂ zero (by simp) (by simp) (by simp) (by simp) (by simp), h0₁]
    have hT₂ : PermListAt w y₂.mem (y₂.regs pT) T F₂ := by
      rw [kp₂ pT (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact (hT₁.mono_mem hmem₂).mono hlo₂
    have hne : ¬(t + 1 = 0) := by omega
    rcases hp : pickIdx O (PermGroup.order O T) t
        (searchCands O T (PermGroup.order O T)) with _ | H
    · -- no subgroup: `⟨p, T⟩`
      have hfnd0 : y₂.regs fnd = 0 := by simp [hfnd₂, hp]
      obtain ⟨y₃, h₃, hout₃, hfr₃, hmem₃, hkeep₃⟩ := out_exec C y₂ hF₂ y₂nn y₂one hT₂
        (hfit.of_le (by rw [hal]; omega))
      refine WP.branch_eq htf1 h0₁ (fun h => absurd h hne)
        (fun _ => WP.seq (WP.of_execWithin h₂ (WP.branch_eq hfnd0 y₂zero
          (fun _ => WP.of_execWithin h₃ ?_) (fun h => absurd rfl h))))
      refine ⟨by rw [htm]; omega, by rw [finOut_of_pickIdx_none O T hd hp]; exact hout₃,
        by omega, by rw [hal]; omega,
        fun a ha => by rw [hmem₃ a (by omega), hmem₂ a (by omega), hmem₁ a ha], fun q hq => ?_⟩
      rw [hkeep₃ q (by omega) (by omega) (by omega),
        kp₂ q (by omega) (by omega) (by omega) (by omega) (by omega), hkeep₁ q hq]
    · -- a subgroup `H` of index `t`
      have hfnd1 : y₂.regs fnd = 1 := by simp [hfnd₂, hp]
      have hH₂ := hres₂ H hp
      have hHl : H.length < p * p + p * p + 3 := by
        have := length_le_of_pickIdx_eq_some O T hp
        omega
      obtain ⟨y₃, h₃, hout₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ := tail_exec C hw y₂ hF₂ y₂nn
        (by rw [kp₂ beta (by simp) (by simp) (by simp) (by simp) (by simp), y₁beta])
        (by rw [kp₂ half (by simp) (by simp) (by simp) (by simp) (by simp), y₁half])
        y₂one htt₂ htlt hT₂ hH₂ hHl (hfit.of_le (by rw [hal]; omega))
      refine WP.branch_eq htf1 h0₁ (fun h => absurd h hne)
        (fun _ => WP.seq (WP.of_execWithin h₂ (WP.branch_eq hfnd1 y₂zero
          (fun h => absurd h (by omega)) (fun _ => WP.of_execWithin h₃ ?_))))
      refine ⟨by rw [htm]; omega, by rw [finOut_eq_tail O T hd hp]; exact hout₃,
        by omega, by rw [hal]; omega,
        fun a ha => by rw [hmem₃ a (by omega), hmem₂ a (by omega), hmem₁ a ha], fun q hq => ?_⟩
      rw [hkeep₃ q hq, kp₂ q (by omega) (by omega) (by omega) (by omega) (by omega), hkeep₁ q hq]

/-- **The last step on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (32 + FB C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {p f : ℕ} {T : List (Equiv.Perm (Fin p))}
    (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = p)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hT : PermListAt w x.mem (x.regs (gr pT)) T f) (hfit : Fits w (f + alloc C p T.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C p T.length) ∧
      DegPermListAt w y.mem (y.regs (gr res)) (finOut O T) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C p T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (32 + FB C), q.val < 4 → y.regs (gr q) = x.regs (gr q)) ∧
      ∀ j, (∀ i, gr i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hn hbeta hhalf hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end FinRepW

end ShortestVectorLIP.WordRAM.KL90W
