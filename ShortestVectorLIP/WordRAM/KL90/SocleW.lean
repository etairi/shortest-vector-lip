import ShortestVectorLIP.WordRAM.KL90.SfLoopW
import ShortestVectorLIP.WordRAM.KL90.PreimageW
import ShortestVectorLIP.WordRAM.KL90.RadImagesCode
import ShortestVectorLIP.WordRAM.KL90.PNSWLoopCost
import ShortestVectorLIP.Algorithm.KL90.SocleBridge

/-!
# [KL90] stage W5 on the word RAM: P15(i) for `K = Rad G`

Word-RAM (Level W) refinement of `socleOut O p gG` (`Algorithm/KL90/SocleSpec.lean`): the pruned
generators of `ψ⁻¹(⟨⋃ T_f⟩)` for `ψ` the radical-chain action (`radImages`) and `T_f` the socle
factors of `ψ(G)`. No result of the paper is proved here.

## Level F

* `pnsSizeOK_pnsFn`: Luks's test returns at most `(m + m²)²` generators (`length_pns_le`).
* `socleOut_nil`: on the empty input the output is `[]` in every degree (the degree cannot be read
  from an empty list).

## Codes

* `pnsFnCodeOf R C : PnsFnCodeW (pnsFn O)`: kl-w4's `PnsW.program R C` with the bound `pnsTimeB`.
* `SocleW.program C P Z R` (`32 + KB` registers: `pG 0, pK 1, beta 2, half 3, frontier 4, res 5,
  …`; one bank at `32` shared by `R.code`, `SfLoopW`, `FlattenW`, `PreimageGensW`, `PruneW`): the
  empty list if `gG = []`; otherwise the degree `N` from the first generator, `X = radImages O gG`
  (`R`), `socleFactors O p N X` (`SfLoopW`), its flattening (`FlattenW`), `preimageGens O gG X _`
  (`PreimageGensW`) and `prune` (`PruneW`). **`exec`**: `socleOut O p gG` within `time C P Z R N |gG|`
  instructions (monotone).
* `SocleW.socleCodeOf … : QuotientSocleCode (kl90SocleOracleOf O p hp)` from a polynomial time
  certificate `SocleCert` (one fixed program: `socleCodeOf_code`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle)

/-- **Luks's test returns small subgroups.** -/
theorem pnsSizeOK_pnsFn : PnsSizeOK (pnsFn O) := fun _ _ _ h => length_pns_le h

/-- **The empty input**: `socleOut O p [] = []` in every degree. -/
theorem socleOut_nil (p : PNSFn) {N : ℕ} : socleOut O p ([] : List (Equiv.Perm (Fin N))) = [] := by
  have hX : radImages O ([] : List (Equiv.Perm (Fin N))) = [] :=
    List.eq_nil_of_length_eq_zero (by rw [length_radImages]; rfl)
  have hsf : socleFactors O p N ([] : List (Equiv.Perm (Fin N))) = [] := by
    show sfRec O p (N * N + 1) ([], []) = []
    rw [sfRec_succ]
    rfl
  have hφ : IsHomOn (Subgroup.closure (Set.ofPred fun x => x ∈ ([] : List (Equiv.Perm (Fin N)))))
      (fun g : Equiv.Perm (Fin N) => g) := fun _ _ _ _ => rfl
  have hker := kernelGens_mem O hφ
  unfold socleOut
  rw [hX, hsf]
  apply List.eq_nil_of_length_eq_zero
  refine Nat.le_zero.1 ((PermGroup.length_prune_le O _).trans (le_of_eq ?_))
  have hbot : Subgroup.closure {y | y ∈ preimageGens O ([] : List (Equiv.Perm (Fin N))) []
      ([] : List (List (Equiv.Perm (Fin N)))).flatten} = ⊥ := by
    rw [Subgroup.closure_eq_bot_iff]
    intro y hy
    have hy' : y ∈ kernelGens O ([] : List (Equiv.Perm (Fin N))) (([] : List (Equiv.Perm (Fin N))).map fun g => g) := by
      simpa [preimageGens] using hy
    have := hker y hy'
    simpa using this
  rw [hbot]
  simp

end LevelF

/-! ### Luks's test as a `PnsFnCodeW` -/

/-- **Luks's simplicity test on the word RAM** (kl-w4's `PnsW.program R C` with the bound
`pnsTimeB`) as a code for `pnsFn O`. -/
def pnsFnCodeOf {O : MembershipOracle} (R : PnsRoundCode O) (C : MembershipCode O) :
    PnsFnCodeW (pnsFn O) where
  r := 14 + (PnsTransW.pnsCodeData R).r + 16 + PnsW.eb C
  code := PnsW.program R C
  pT := PnsW.pT
  nn := PnsW.nn
  beta := PnsW.beta
  half := PnsW.half
  frontier := PnsW.frontier
  res := PnsW.res
  roles_nodup := by simp [Fin.ext_iff]
  time := PnsW.pnsTimeB R C
  time_mono := fun hm hs => PnsW.pnsTimeB_mono R C hm hs
  exec := fun {_} x {_ _} {_} hw hbeta hhalf hf hnn hT hfit =>
    PnsW.execB R C x hw hbeta hhalf hf hnn hT hfit

/-- **One fixed program**: the code of `pnsFnCodeOf R C` is `PnsW.program R C`. -/
theorem pnsFnCodeOf_code {O : MembershipOracle} (R : PnsRoundCode O) (C : MembershipCode O) :
    (pnsFnCodeOf R C).code = PnsW.program R C := rfl

/-! ### The program -/

/-- The distinct roles of a radical-chain code. -/
theorem radImagesCodeW_roles_ne {O : MembershipOracle} (R : RadImagesCodeW O) :
    R.pS ≠ R.nn ∧ R.pS ≠ R.beta ∧ R.pS ≠ R.half ∧ R.pS ≠ R.frontier ∧ R.pS ≠ R.res ∧
    R.nn ≠ R.beta ∧ R.nn ≠ R.half ∧ R.nn ≠ R.frontier ∧ R.nn ≠ R.res ∧
    R.beta ≠ R.half ∧ R.beta ≠ R.frontier ∧ R.beta ≠ R.res ∧ R.half ≠ R.frontier ∧
    R.half ≠ R.res ∧ R.frontier ≠ R.res := by
  have h := R.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

namespace SocleW

variable {O : MembershipOracle} {p : PNSFn}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (P : PnsFnCodeW p) (Z : CentralizerCodeW O)
    (R : RadImagesCodeW O) : ℕ :=
  max (max R.r (32 + SfLoopW.KB C P Z)) (max (16 + PreimageGensW.bk C) (max (C.r + 16) 28))

section Banks

variable {C : MembershipCode O} {P : PnsFnCodeW p} {Z : CentralizerCodeW O} {R : RadImagesCodeW O}

theorem le_KB_r : R.r ≤ KB C P Z R := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_KB_s : 32 + SfLoopW.KB C P Z ≤ KB C P Z R :=
  le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_KB_e : 16 + PreimageGensW.bk C ≤ KB C P Z R :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KB_q : C.r + 16 ≤ KB C P Z R :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
theorem le_KB_f : 28 ≤ KB C P Z R :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

end Banks

variable (C : MembershipCode O) (P : PnsFnCodeW p) (Z : CentralizerCodeW O) (R : RadImagesCodeW O)

/-- The bank of the radical-chain code. -/
def rb (j : Fin R.r) : Fin (32 + KB C P Z R) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_r (C := C) (P := P) (Z := Z) (R := R); omega⟩
/-- The bank of `SfLoopW`. -/
def sb (j : Fin (32 + SfLoopW.KB C P Z)) : Fin (32 + KB C P Z R) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_s (C := C) (P := P) (Z := Z) (R := R); omega⟩
/-- The bank of `FlattenW`. -/
def fb (j : Fin (16 + 12)) : Fin (32 + KB C P Z R) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_f (C := C) (P := P) (Z := Z) (R := R); omega⟩
/-- The bank of `PreimageGensW`. -/
def eb (j : Fin (16 + PreimageGensW.bk C)) : Fin (32 + KB C P Z R) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_e (C := C) (P := P) (Z := Z) (R := R); omega⟩
/-- The bank of `PruneW`. -/
def qb (j : Fin (C.r + 16)) : Fin (32 + KB C P Z R) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_q (C := C) (P := P) (Z := Z) (R := R); omega⟩

theorem rb_injective : (rb C P Z R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [rb] at this; exact Fin.ext (by omega)
theorem sb_injective : (sb C P Z R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)
theorem fb_injective : (fb C P Z R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [fb] at this; exact Fin.ext (by omega)
theorem eb_injective : (eb C P Z R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [eb] at this; exact Fin.ext (by omega)
theorem qb_injective : (qb C P Z R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [qb] at this; exact Fin.ext (by omega)
theorem rb_ne (j : Fin R.r) (i : Fin (32 + KB C P Z R)) (hi : i.val < 32) : rb C P Z R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [rb] at this; omega
theorem sb_ne (j : Fin (32 + SfLoopW.KB C P Z)) (i : Fin (32 + KB C P Z R)) (hi : i.val < 32) :
    sb C P Z R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega
theorem fb_ne (j : Fin (16 + 12)) (i : Fin (32 + KB C P Z R)) (hi : i.val < 32) :
    fb C P Z R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [fb] at this; omega
theorem eb_ne (j : Fin (16 + PreimageGensW.bk C)) (i : Fin (32 + KB C P Z R)) (hi : i.val < 32) :
    eb C P Z R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [eb] at this; omega
theorem qb_ne (j : Fin (C.r + 16)) (i : Fin (32 + KB C P Z R)) (hi : i.val < 32) :
    qb C P Z R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [qb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators of `G` (kept). -/
abbrev pG : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the generators of `K` (kept, not read). -/
abbrev pK : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the address of `socleOut O p gG`. -/
abbrev res : Fin (32 + M) := ⟨5, by omega⟩
/-- The degree `N`. -/
abbrev nn : Fin (32 + M) := ⟨6, by omega⟩
/-- `|gG|`. -/
abbrev ng : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨8, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨9, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨10, by omega⟩
/-- The images `X = radImages O gG`. -/
abbrev pX : Fin (32 + M) := ⟨11, by omega⟩
/-- The socle factors of `⟨X⟩`. -/
abbrev pF : Fin (32 + M) := ⟨12, by omega⟩
/-- Their flattening. -/
abbrev pFf : Fin (32 + M) := ⟨13, by omega⟩
/-- The preimage. -/
abbrev pP : Fin (32 + M) := ⟨14, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {P : PnsFnCodeW p} {Z : CentralizerCodeW O} {R : RadImagesCodeW O}

abbrev rS : Fin (32 + KB C P Z R) := rb C P Z R R.pS
abbrev rN : Fin (32 + KB C P Z R) := rb C P Z R R.nn
abbrev rBeta : Fin (32 + KB C P Z R) := rb C P Z R R.beta
abbrev rHalf : Fin (32 + KB C P Z R) := rb C P Z R R.half
abbrev rFr : Fin (32 + KB C P Z R) := rb C P Z R R.frontier
abbrev rRes : Fin (32 + KB C P Z R) := rb C P Z R R.res
abbrev sS : Fin (32 + KB C P Z R) := sb C P Z R SfLoopW.pS
abbrev sN : Fin (32 + KB C P Z R) := sb C P Z R SfLoopW.nn
abbrev sBeta : Fin (32 + KB C P Z R) := sb C P Z R SfLoopW.beta
abbrev sHalf : Fin (32 + KB C P Z R) := sb C P Z R SfLoopW.half
abbrev sFr : Fin (32 + KB C P Z R) := sb C P Z R SfLoopW.frontier
abbrev sRes : Fin (32 + KB C P Z R) := sb C P Z R SfLoopW.res
abbrev fL : Fin (32 + KB C P Z R) := fb C P Z R FlattenW.pL
abbrev fFr : Fin (32 + KB C P Z R) := fb C P Z R FlattenW.frontier
abbrev fRes : Fin (32 + KB C P Z R) := fb C P Z R FlattenW.res
abbrev eS : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.pS
abbrev eT : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.pT
abbrev eU : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.pU
abbrev eN : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.nn
abbrev eM : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.mm
abbrev eBeta : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.beta
abbrev eHalf : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.half
abbrev eFr : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.frontier
abbrev eRes : Fin (32 + KB C P Z R) := eb C P Z R PreimageGensW.res
abbrev qPl : Fin (32 + KB C P Z R) := qb C P Z R PruneW.pl
abbrev qBeta : Fin (32 + KB C P Z R) := qb C P Z R PruneW.beta
abbrev qHalf : Fin (32 + KB C P Z R) := qb C P Z R PruneW.half
abbrev qFr : Fin (32 + KB C P Z R) := qb C P Z R PruneW.frontier
abbrev qRes : Fin (32 + KB C P Z R) := qb C P Z R PruneW.res

end BRegs

/-- **The main path** (`gG ≠ []`). -/
def main : Code .standard (32 + KB C P Z R) := ram[
  t ← pG + one; t ← *t; nn ← *t;
  rS ← pG; rN ← nn; rBeta ← beta; rHalf ← half; rFr ← frontier;
  ⟪R.code.rename (rb C P Z R)⟫; pX ← rRes; frontier ← rFr;
  sS ← pX; sN ← nn; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SfLoopW.program C P Z).rename (sb C P Z R)⟫; pF ← sRes; frontier ← sFr;
  fL ← pF; fFr ← frontier; ⟪FlattenW.program.rename (fb C P Z R)⟫; pFf ← fRes; frontier ← fFr;
  eS ← pG; eT ← pX; eU ← pFf; eN ← nn; eM ← nn; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪(PreimageGensW.program C).rename (eb C P Z R)⟫; pP ← eRes; frontier ← eFr;
  qPl ← pP; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(PruneW.program C).rename (qb C P Z R)⟫; res ← qRes; frontier ← qFr ]

/-- **P15(i) for `K = Rad G`**: `socleOut O p gG`. -/
def program : Code .standard (32 + KB C P Z R) := ram[
  one ← #1; zero ← #0; ng ← *pG;
  if ng = zero then [ res ← frontier; *res ← zero; t ← frontier + one; frontier ← t ]
  else [ ⟪main C P Z R⟫ ] ]

/-- The bound on the flattened socle factors. -/
abbrev flatB (N g : ℕ) : ℕ := SfLoopW.facB N * SfLoopW.genB N g

/-- **The instruction bound** of the main path, for degree `N` and `g = |gG|`. -/
def mainT (N g : ℕ) : ℕ :=
  R.time N g + SfLoopW.time C P Z N g + FlattenW.time (SfLoopW.facB N) (SfLoopW.genB N g) +
    FlattenW.alloc (SfLoopW.facB N) (SfLoopW.genB N g) +
    PreimageGensW.time C N N g g (flatB N g) + PreimageGensW.alloc C N N g g (flatB N g) +
    PruneW.time C N (flatB N g + (N + N) * (N + N)) +
    PruneW.alloc C N (flatB N g + (N + N) * (N + N)) + 100

/-- **The instruction bound** for degree `N` and `g = |gG|`. -/
def time (N g : ℕ) : ℕ := mainT C P Z R N g + 20

theorem preTime_mono_u {N g u u' : ℕ} (h : u ≤ u') :
    PreimageGensW.time C N N g g u ≤ PreimageGensW.time C N N g g u' := by
  unfold PreimageGensW.time PermListAppendW.time
  have := PnsW.slpMapListTime_mono C (a := N) (b := N) (s := g) (le_refl N) h
  omega

theorem preAlloc_mono_u {N g u u' : ℕ} (h : u ≤ u') :
    PreimageGensW.alloc C N N g g u ≤ PreimageGensW.alloc C N N g g u' := by
  unfold PreimageGensW.alloc
  have := PnsW.slpMapListAlloc_mono C (a := N) (b := N) (s := g) (le_refl N) h
  omega

set_option maxHeartbeats 32000000 in
/-- **The main path.** -/
theorem main_exec (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C P Z R)) {N f : ℕ}
    {gG : List (Equiv.Perm (Fin N))} (hg : 0 < gG.length) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (h1 : x.regs one = 1)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hfit : Fits w (f + mainT C P Z R N gG.length)) :
    ∃ y, ExecWithin w (main C P Z R) x y (mainT C P Z R N gG.length) ∧
      PermListAt w y.mem (y.regs res) (socleOut O p gG) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + mainT C P Z R N gG.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ r : Fin (32 + KB C P Z R), r.val < 4 → y.regs r = x.regs r := by
  have hmT : mainT C P Z R N gG.length = R.time N gG.length + SfLoopW.time C P Z N gG.length +
      FlattenW.time (SfLoopW.facB N) (SfLoopW.genB N gG.length) +
      FlattenW.alloc (SfLoopW.facB N) (SfLoopW.genB N gG.length) +
      PreimageGensW.time C N N gG.length gG.length (flatB N gG.length) + PreimageGensW.alloc C N N gG.length gG.length (flatB N gG.length) +
      PruneW.time C N (flatB N gG.length + (N + N) * (N + N)) +
      PruneW.alloc C N (flatB N gG.length + (N + N) * (N + N)) + 100 := rfl
  -- the degree from the first generator
  have hq1 : x.regs pG + 1 < f := by have := hG.1; omega
  have hP0 : PermAt w x.mem (x.mem (x.regs pG + 1)) gG[0] f := hG.2.2 0 hg
  have hdeg : x.mem (x.mem (x.regs pG + 1)) = N := hP0.2.1
  have hp0 : x.mem (x.regs pG + 1) + 1 + N ≤ f := hP0.1
  have fq1 : Fits w (x.regs pG + 1) := hfit.of_le (by omega)
  have fp0 : Fits w (x.mem (x.regs pG + 1)) := hfit.of_le (by omega)
  -- the Level-F objects and their sizes
  set X := radImages O gG with hXdef
  have hXl : X.length = gG.length := length_radImages gG
  set Fs := socleFactors O p N X with hFsdef
  have hFsE : Fs = (stopIter (sfP (n := N)) (sfG O p X) (X, []) (N * N + 1)).2.2 :=
    sfRec_eq_stopIter O p X X (N * N + 1)
  have hFsl : Fs.length ≤ SfLoopW.facB N := by
    rw [hFsE]; exact length_stopIter_sf_snd_le O p X X (N * N + 1)
  have hFse : ∀ e ∈ Fs, e.length ≤ SfLoopW.genB N gG.length := by
    rw [hFsE, ← hXl]; exact length_of_mem_stopIter_sf_snd O p X X (N * N + 1)
  have hFfl : Fs.flatten.length ≤ flatB N gG.length := by
    have := FlattenW.length_flatten_take_le hFse Fs.length
    rw [List.take_of_length_le (le_refl _)] at this
    exact this.trans (Nat.mul_le_mul_right _ hFsl)
  have hPl : (preimageGens O gG X Fs.flatten).length ≤ flatB N gG.length + (N + N) * (N + N) := by
    unfold preimageGens
    rw [List.length_append, List.length_map]
    have := length_kernelGens_le O gG X
    omega
  have t1 := SfLoopW.time_mono C P Z (le_refl N) (le_of_eq hXl)
  have t2 := FlattenW.time_mono hFsl (le_refl (SfLoopW.genB N gG.length))
  have t3 := FlattenW.alloc_mono hFsl (le_refl (SfLoopW.genB N gG.length))
  have t4 := preTime_mono_u C (N := N) (g := gG.length) hFfl
  have t5 := preAlloc_mono_u C (N := N) (g := gG.length) hFfl
  have t4' : PreimageGensW.time C N N gG.length X.length Fs.flatten.length ≤
      PreimageGensW.time C N N gG.length gG.length (flatB N gG.length) := by rw [hXl]; exact t4
  have t5' : PreimageGensW.alloc C N N gG.length X.length Fs.flatten.length ≤
      PreimageGensW.alloc C N N gG.length gG.length (flatB N gG.length) := by rw [hXl]; exact t5
  have t6 := SsubW.pruneTime_mono' C (N := N) hPl
  have t7 := SsubW.pruneAlloc_mono' C (N := N) hPl
  obtain ⟨rd1, rd2, rd3, rd4, -, rd6, rd7, rd8, -, rd10, rd11, -, rd13, -, -⟩ :=
    radImagesCodeW_roles_ne R
  have hRi := rb_injective C P Z R
  have r1 : rS (C := C) (P := P) (Z := Z) (R := R) ≠ rN := fun e => rd1 (hRi e)
  have r2 : rS (C := C) (P := P) (Z := Z) (R := R) ≠ rBeta := fun e => rd2 (hRi e)
  have r3 : rS (C := C) (P := P) (Z := Z) (R := R) ≠ rHalf := fun e => rd3 (hRi e)
  have r4 : rS (C := C) (P := P) (Z := Z) (R := R) ≠ rFr := fun e => rd4 (hRi e)
  have r6 : rN (C := C) (P := P) (Z := Z) (R := R) ≠ rBeta := fun e => rd6 (hRi e)
  have r7 : rN (C := C) (P := P) (Z := Z) (R := R) ≠ rHalf := fun e => rd7 (hRi e)
  have r8 : rN (C := C) (P := P) (Z := Z) (R := R) ≠ rFr := fun e => rd8 (hRi e)
  have r10 : rBeta (C := C) (P := P) (Z := Z) (R := R) ≠ rHalf := fun e => rd10 (hRi e)
  have r11 : rBeta (C := C) (P := P) (Z := Z) (R := R) ≠ rFr := fun e => rd11 (hRi e)
  have r13 : rHalf (C := C) (P := P) (Z := Z) (R := R) ≠ rFr := fun e => rd13 (hRi e)
  have sS_sN : sS (C := C) (P := P) (Z := Z) (R := R) ≠ sN := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sS_sBeta : sS (C := C) (P := P) (Z := Z) (R := R) ≠ sBeta := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sS_sHalf : sS (C := C) (P := P) (Z := Z) (R := R) ≠ sHalf := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sS_sFr : sS (C := C) (P := P) (Z := Z) (R := R) ≠ sFr := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sN_sBeta : sN (C := C) (P := P) (Z := Z) (R := R) ≠ sBeta := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sN_sHalf : sN (C := C) (P := P) (Z := Z) (R := R) ≠ sHalf := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sN_sFr : sN (C := C) (P := P) (Z := Z) (R := R) ≠ sFr := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sBeta_sHalf : sBeta (C := C) (P := P) (Z := Z) (R := R) ≠ sHalf := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sBeta_sFr : sBeta (C := C) (P := P) (Z := Z) (R := R) ≠ sFr := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have sHalf_sFr : sHalf (C := C) (P := P) (Z := Z) (R := R) ≠ sFr := fun e => by
    have := congrArg Fin.val e; simp [sb] at this
  have fL_fFr : fL (C := C) (P := P) (Z := Z) (R := R) ≠ fFr := fun e => by
    have := congrArg Fin.val e; simp [fb] at this
  have eS_eT : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eT := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eU : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eU := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eN : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eN := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eM : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eBeta : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eHalf : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eFr : eS (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eU : eT (C := C) (P := P) (Z := Z) (R := R) ≠ eU := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eN : eT (C := C) (P := P) (Z := Z) (R := R) ≠ eN := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eM : eT (C := C) (P := P) (Z := Z) (R := R) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eBeta : eT (C := C) (P := P) (Z := Z) (R := R) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eHalf : eT (C := C) (P := P) (Z := Z) (R := R) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eFr : eT (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eN : eU (C := C) (P := P) (Z := Z) (R := R) ≠ eN := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eM : eU (C := C) (P := P) (Z := Z) (R := R) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eBeta : eU (C := C) (P := P) (Z := Z) (R := R) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eHalf : eU (C := C) (P := P) (Z := Z) (R := R) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eFr : eU (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eM : eN (C := C) (P := P) (Z := Z) (R := R) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eBeta : eN (C := C) (P := P) (Z := Z) (R := R) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eHalf : eN (C := C) (P := P) (Z := Z) (R := R) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eFr : eN (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eM_eBeta : eM (C := C) (P := P) (Z := Z) (R := R) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eM_eHalf : eM (C := C) (P := P) (Z := Z) (R := R) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eM_eFr : eM (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eBeta_eHalf : eBeta (C := C) (P := P) (Z := Z) (R := R) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eBeta_eFr : eBeta (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eHalf_eFr : eHalf (C := C) (P := P) (Z := Z) (R := R) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have qPl_qBeta : qPl (C := C) (P := P) (Z := Z) (R := R) ≠ qBeta := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qPl_qHalf : qPl (C := C) (P := P) (Z := Z) (R := R) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qPl_qFr : qPl (C := C) (P := P) (Z := Z) (R := R) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qBeta_qHalf : qBeta (C := C) (P := P) (Z := Z) (R := R) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qBeta_qFr : qBeta (C := C) (P := P) (Z := Z) (R := R) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qHalf_qFr : qHalf (C := C) (P := P) (Z := Z) (R := R) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  unfold main
  wram_exec [h1, hdeg]
  -- `X = radImages O gG`
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    R.exec_rename hRi y₁ (n := N) (f := f) (S := gG) hw
      (by show y₁.regs rBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs rHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs rFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs rN = N; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs rS) gG f; rw [em₁]; subst hy₁; wram_simp; exact hG)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r fun k => rb_ne C P Z R k r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs rFr = v := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ v, y₂.regs rRes = v := ⟨_, rfl⟩
  have hX₂ : PermListAt w y₂.mem PX X F₁ := by rw [← hPX, ← hF₁]; exact hout₂
  have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ f + R.time N gG.length := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₁c : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → r ≠ t → r ≠ nn → y₁.regs r = x.regs r := by
    intro r hr d1 d2
    have e1 : ∀ k, rb C P Z R k ≠ r := fun k => rb_ne C P Z R k r hr
    subst hy₁; wram_simp
  have y₁nn : y₁.regs nn = N := by subst hy₁; wram_simp
  -- the socle factors of `⟨X⟩`
  wram_exec [hPX, hF₁, k₂ nn (by simp), y₁nn, k₂ beta (by simp), y₁c beta (by simp) (by simp)
    (by simp), hbeta, k₂ half (by simp), y₁c half (by simp) (by simp) (by simp), hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hout₄, hlo₄, hhi₄, hmem₄, -, hframe₄⟩ :=
    SfLoopW.exec_rename C P Z hp (sb_injective C P Z R) y₃ (n := N) (f := F₁) (S := X) hw
      (by show y₃.regs sBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs sHalf = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs sFr = F₁; subst hy₃; wram_simp)
      (by show y₃.regs sN = N; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs sS) X F₁; rw [em₃]; subst hy₃; wram_simp; exact hX₂)
      (hfit.of_le (by rw [hXl]; omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r fun k => sb_ne C P Z R k r hr
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs sFr = v := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ v, y₄.regs sRes = v := ⟨_, rfl⟩
  have hF₄ : PermListListAt w y₄.mem PF Fs F₂ := by rw [← hPF, ← hF₂]; exact hout₄
  have hlo₄' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hhi₄' : F₂ ≤ F₁ + SfLoopW.time C P Z N X.length := by rw [← hF₂]; exact hhi₄
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  -- flatten
  wram_exec [hPF, hF₂]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, hout₆, hlo₆, hhi₆, hmem₆, -, hframe₆⟩ :=
    FlattenW.exec_rename (fb C P Z R) (fb_injective C P Z R) y₅ (L := Fs)
      (a := SfLoopW.genB N gG.length) (f := F₂)
      (by show y₅.regs fFr = F₂; subst hy₅; wram_simp)
      (by show PermListListAt w y₅.mem (y₅.regs fL) Fs F₂; rw [em₅]; subst hy₅; wram_simp
          exact hF₄)
      hFse (hfit.of_le (by rw [hXl] at hhi₄'; omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → y₆.regs r = y₅.regs r :=
    fun r hr => hframe₆ r fun k => fb_ne C P Z R k r hr
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs fFr = v := ⟨_, rfl⟩
  obtain ⟨PFf, hPFf⟩ : ∃ v, y₆.regs fRes = v := ⟨_, rfl⟩
  have hFf₆ : PermListAt w y₆.mem PFf Fs.flatten F₃ := by rw [← hPFf, ← hF₃]; exact hout₆
  have hlo₆' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₆
  have hhi₆' : F₃ ≤ F₂ + FlattenW.alloc Fs.length (SfLoopW.genB N gG.length) := by rw [← hF₃]; exact hhi₆
  have m₆ : ∀ a < F₂, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  -- the registers kept so far
  have back : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → r ≠ t → r ≠ nn → r ≠ pX → r ≠ frontier →
      r ≠ pF → y₆.regs r = x.regs r := by
    intro r hr d1 d2 d3 d4 d5
    rw [k₆ r hr]
    have e1 : ∀ k, fb C P Z R k ≠ r := fun k => fb_ne C P Z R k r hr
    have e2 : ∀ k, sb C P Z R k ≠ r := fun k => sb_ne C P Z R k r hr
    subst hy₅; wram_simp
    rw [k₄ r hr]; subst hy₃; wram_simp
    rw [k₂ r hr]; exact y₁c r hr d1 d2
  have y6nn : y₆.regs nn = N := by
    rw [k₆ nn (by simp)]; subst hy₅; wram_simp; rw [k₄ nn (by simp)]; subst hy₃; wram_simp
    rw [k₂ nn (by simp), y₁nn]
  have y6pX : y₆.regs pX = PX := by
    rw [k₆ pX (by simp)]; subst hy₅; wram_simp; rw [k₄ pX (by simp)]; subst hy₃; wram_simp
  have y6pG := back pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have y6b := (back beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have y6h := (back half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
  have hG₆ : PermListAt w y₆.mem (x.regs pG) gG F₃ := by
    refine (hG.mono_mem fun a ha => ?_).mono (by omega)
    rw [m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  have hX₆ : PermListAt w y₆.mem PX X F₃ := by
    refine (hX₂.mono_mem fun a ha => ?_).mono (by omega)
    rw [m₆ a (by omega), m₄ a ha]
  -- the preimage
  wram_exec [hPFf, hF₃, y6pG, y6pX, y6nn, y6b, y6h]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  obtain ⟨y₈, hy₈, hout₈, hres₈, hhi₈, hmem₈, -, -, -, -, -, -, -, hframe₈⟩ :=
    PreimageGensW.exec_rename C (eb C P Z R) (eb_injective C P Z R) hw y₇ (n := N) (m := N)
      (f := F₃) (S := gG) (T := X) (U := Fs.flatten)
      (by show y₇.regs eFr = F₃; subst hy₇; wram_simp)
      (by show y₇.regs eN = N; subst hy₇; wram_simp)
      (by show y₇.regs eM = N; subst hy₇; wram_simp)
      (by show y₇.regs eBeta = radix w; subst hy₇; wram_simp)
      (by show y₇.regs eHalf = w / 2; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs eS) gG F₃; rw [em₇]; subst hy₇; wram_simp; exact hG₆)
      (by show PermListAt w y₇.mem (y₇.regs eT) X F₃; rw [em₇]; subst hy₇; wram_simp; exact hX₆)
      (by show PermListAt w y₇.mem (y₇.regs eU) Fs.flatten F₃; rw [em₇]; subst hy₇; wram_simp
          exact hFf₆)
      (hfit.of_le (by rw [hXl] at hhi₄' ⊢; omega))
  refine WP.of_execWithin hy₈ ?_
  have k₈ : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → y₈.regs r = y₇.regs r :=
    fun r hr => hframe₈ r fun k => eb_ne C P Z R k r hr
  obtain ⟨F₄, hF₄'⟩ : ∃ v, y₈.regs eFr = v := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ v, y₈.regs eRes = v := ⟨_, rfl⟩
  have hP₈ : PermListAt w y₈.mem PP (preimageGens O gG X Fs.flatten) F₄ := by
    rw [← hPP, ← hF₄']; exact hout₈
  have hhi₈' : F₄ ≤ F₃ + PreimageGensW.alloc C N N gG.length X.length Fs.flatten.length := by
    rw [← hF₄']; exact hhi₈
  have hlo₈' : F₃ ≤ F₄ := by
    have h1 := hP₈.1
    have h2 : F₃ ≤ PP := by rw [← hPP]; exact hres₈
    omega
  have m₈ : ∀ a < F₃, y₈.mem a = y₆.mem a := fun a ha => by rw [hmem₈ a ha, em₇]
  have y8b : y₈.regs beta = radix w := by rw [k₈ beta (by simp)]; subst hy₇; wram_simp [y6b]
  have y8h : y₈.regs half = w / 2 := by rw [k₈ half (by simp)]; subst hy₇; wram_simp [y6h]
  -- prune
  wram_exec [hPP, hF₄', y8b, y8h]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hPl' := hPl
  rw [hXl] at hhi₈'
  obtain ⟨y₁₀, hy₁₀, hres₁₀, hpr₁₀, -, -, hfr₁₀, hmem₁₀, -, -, -, hframe₁₀⟩ :=
    PruneW.exec_rename C (qb C P Z R) (qb_injective C P Z R) hw y₉ (ps := preimageGens O gG X Fs.flatten)
      (f := F₄)
      (by show y₉.regs qFr = F₄; subst hy₉; wram_simp)
      (by show y₉.regs qBeta = radix w; subst hy₉; wram_simp)
      (by show y₉.regs qHalf = w / 2; subst hy₉; wram_simp)
      (by show PermListAt w y₉.mem (y₉.regs qPl) _ F₄; rw [em₉]; subst hy₉; wram_simp; exact hP₈)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁₀ ?_
  have k₁₀ : ∀ r : Fin (32 + KB C P Z R), r.val < 32 → y₁₀.regs r = y₉.regs r :=
    fun r hr => hframe₁₀ r fun k => qb_ne C P Z R k r hr
  have hfr₁₀' : y₁₀.regs qFr = F₄ + 2 + 2 * (preimageGens O gG X Fs.flatten).length := hfr₁₀
  have hres₁₀' : y₁₀.regs qRes = F₄ := hres₁₀
  have hPA : PruneW.alloc C N (preimageGens O gG X Fs.flatten).length =
      2 + 2 * (preimageGens O gG X Fs.flatten).length +
        citedPolyBound C.c (N + (preimageGens O gG X Fs.flatten).length) := rfl
  wram_exec [hres₁₀', hfr₁₀']
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun r hr => ?_⟩
  · wram_simp
    rw [hfr₁₀] at hpr₁₀
    exact hpr₁₀
  · wram_simp
    rw [hmem₁₀ a (by omega), em₉, m₈ a (by omega), m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  · have n1 : r ≠ res := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
    have n2 : r ≠ frontier := Fin.ne_of_val_ne (by show r.val ≠ 4; omega)
    wram_simp
    rw [k₁₀ r (by omega)]
    have e1 : ∀ k, qb C P Z R k ≠ r := fun k => qb_ne C P Z R k r (by omega)
    subst hy₉; wram_simp
    rw [k₈ r (by omega)]
    have e2 : ∀ k, eb C P Z R k ≠ r := fun k => eb_ne C P Z R k r (by omega)
    subst hy₇; wram_simp
    exact back r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 10; omega))
      (Fin.ne_of_val_ne (by show r.val ≠ 6; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 11; omega))
      n2 (Fin.ne_of_val_ne (by show r.val ≠ 12; omega))

set_option maxHeartbeats 8000000 in
/-- **P15(i) for `K = Rad G` on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, generators `gG`, `gK` (degree `N`) at `pG`, `pK` below the frontier `f`, and
`f + time C P Z R N |gG|` fitting a word, the program puts in `res` a pointer to `socleOut O p gG`
within `time C P Z R N |gG|` instructions. -/
theorem exec (hp : PnsSizeOK p) {w : ℕ} (x : Data (32 + KB C P Z R)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (_hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + time C P Z R N gG.length)) :
    CitedRun w (program C P Z R) x frontier [pG, pK, beta, half] f (time C P Z R N gG.length)
      fun y => PermListAt w y.mem (y.regs res) (socleOut O p gG) (y.regs frontier) := by
  have htime : time C P Z R N gG.length = mainT C P Z R N gG.length + 20 := rfl
  have hmT : 100 ≤ mainT C P Z R N gG.length := by unfold mainT; omega
  have hng : x.mem (x.regs pG) = gG.length := hG.2.1
  have hpG : x.regs pG < f := by have := hG.1; omega
  have fpG : Fits w (x.regs pG) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  rcases Nat.eq_zero_or_pos gG.length with h0 | hpos
  · -- the empty input
    have hnil : gG = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp only [List.length_nil] at hng
    wram_exec [hng, hf]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp, fun r hr => ?_⟩
    · wram_simp
      rw [socleOut_nil]
      exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> wram_simp
  · -- the main path
    have hne : gG.length ≠ 0 := by omega
    wram_exec [hng, hne]
    refine WP.name fun y hy => ?_
    have hym : y.mem = x.mem := by subst hy; rfl
    have hyk : ∀ r : Fin (32 + KB C P Z R), r.val < 5 → y.regs r = x.regs r := by
      intro r hr
      have n1 : r ≠ one := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
      have n2 : r ≠ zero := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      have n3 : r ≠ ng := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
      subst hy; wram_simp
    obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, hk₂⟩ :=
      main_exec C P Z R hp hw y (N := N) (f := f) (gG := gG) hpos
        ((hyk beta (by simp)).trans hbeta) ((hyk half (by simp)).trans hhalf)
        ((hyk frontier (by simp)).trans hf) (by subst hy; wram_simp)
        (by rw [hym, hyk pG (by simp)]; exact hG) (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    refine ⟨by omega, hout₂, hlo₂, by omega, fun a ha => by rw [hmem₂ a ha, hym], fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [hk₂ _ (by simp), hyk _ (by simp)]

/-- `permListsSize` of two lists. -/
theorem permListsSize_pair_eq {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gK] = N + gG.length + gK.length := by
  simp [permListsSize]
  omega

/-- `N²` is below the cited bound of an input of size at least `N`, for `c ≥ 2`. -/
theorem sq_le_citedPolyBound {c N s : ℕ} (hc : 2 ≤ c) (hN : N ≤ s) : N * N ≤ citedPolyBound c s := by
  unfold citedPolyBound
  have h1 : N * N ≤ (s + 1) ^ 2 := by nlinarith
  have h2 : (s + 1) ^ 2 ≤ (s + 1) ^ c := Nat.pow_le_pow_right (by omega) hc
  have h3 : (s + 1) ^ c ≤ (c * (s + 1)) ^ c :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) c
  omega

/-- **The code of P15(i) for `K = Rad G`** (`QuotientSocleCode` of `WordRAM/OracleContracts.lean`),
from a polynomial time certificate: a constant `c ≥ 2` with
`time C P Z R N g ≤ (c (N + g + k + 1))^c`. -/
def socleCodeOf (hp : PnsSizeOK p) (hspec : PNSSpec p) (c : ℕ) (hc : 2 ≤ c)
    (hT : ∀ N g k, time C P Z R N g ≤ citedPolyBound c (N + g + k)) :
    QuotientSocleCode (kl90SocleOracleOf O p hspec) where
  r := 32 + KB C P Z R
  code := program C P Z R
  pG := pG
  pK := pK
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  c := c
  run_size := fun {N} gG _ => by
    rw [kl90SocleOracleOf_run, permListsSize_pair_eq]
    exact (length_socleOut_le O p gG).trans (sq_le_citedPolyBound hc (by omega))
  exec := fun {_} x {N _} {gG gK} hw hbeta hhalf hf hG hK hfit => by
    rw [kl90SocleOracleOf_run]
    have hle : time C P Z R N gG.length ≤ citedPolyBound c (permListsSize [gG, gK]) := by
      rw [permListsSize_pair_eq]; exact hT N gG.length gK.length
    exact PnsW.citedRun_mono (exec C P Z R hp x hw hbeta hhalf hf hG hK
      (hfit.of_le (by omega))) hle

/-- **One fixed program**: the code of `socleCodeOf` is `SocleW.program C P Z R`. -/
theorem socleCodeOf_code (hp : PnsSizeOK p) (hspec : PNSSpec p) (c : ℕ) (hc : 2 ≤ c)
    (hT : ∀ N g k, time C P Z R N g ≤ citedPolyBound c (N + g + k)) :
    (socleCodeOf C P Z R hp hspec c hc hT).code = program C P Z R := rfl

end SocleW

end ShortestVectorLIP.WordRAM.KL90W
