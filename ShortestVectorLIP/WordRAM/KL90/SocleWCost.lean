import ShortestVectorLIP.WordRAM.KL90.SocleW

/-!
# [KL90] stage W5 on the word RAM: the running time of the socle factors and of P15

The instruction bounds of the programs of stage W5 (`SsubW`, `AnyEqW`, `ScanW`, `ConjSubsW`,
`FlattenW`, `SfLoopW`, `SocleW`) are explicit sums and products of the bounds of their parts. This
file puts them in the growth class `PolyB` of `Cost/PolyB.lean` (`f a ≤ A (sz a + 1)^e`), by the
`fun_prop` automation, given cited polynomial bounds `citedPolyBound c (Σ args)` for the parts that
enter as code structures (the simplicity test `P`, the centralizer code `Z`, the radical-chain code
`R`), and turns them into the certificates of the cited contracts. No result of the paper is proved
here.

## Main results

* compositional `PolyB` lemmas for every bound of stage W5 (`SsubW.time_polyB`, …,
  `SfLoopW.time_polyB`, `SocleW.time_polyB`);
* **`SfLoopW.exists_time_le`**: `∃ c ≥ 2, ∀ d s, SfLoopW.time C P Z d s ≤ citedPolyBound c (d + s)`
  (the bound of `sfCodeW`, used by stage W9);
* **`SocleW.exists_time_le`**: the certificate `hT` of `SocleW.socleCodeOf`;
* `SocleW.socleCode`: the `QuotientSocleCode` with the constant chosen from the certificate, and
  `SocleW.kl90SocleCode`: the code of `kl90SocleOracle O hFT hS` from kl-w4's round code (one fixed
  program: `socleCode_code`, `kl90SocleCode_code`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

section CitedPolyB

variable {α : Type*} {sz : SizeFun α}

/-- A two-argument bound below a cited polynomial bound composes polynomially. -/
theorem socleCost_polyB_of_cited₂ {T : ℕ → ℕ → ℕ} {c : ℕ}
    (hT : ∀ a b, T a b ≤ citedPolyBound c (a + b)) {f g : α → ℕ} (hf : PolyB sz f)
    (hg : PolyB sz g) : PolyB sz (fun x => T (f x) (g x)) :=
  (citedPolyBound_polyB c (PolyB.add hf hg)).mono fun _ => hT _ _

/-- A three-argument bound below a cited polynomial bound composes polynomially. -/
theorem socleCost_polyB_of_cited₃ {T : ℕ → ℕ → ℕ → ℕ} {c : ℕ}
    (hT : ∀ a b d, T a b d ≤ citedPolyBound c (a + b + d)) {f g h : α → ℕ} (hf : PolyB sz f)
    (hg : PolyB sz g) (hh : PolyB sz h) : PolyB sz (fun x => T (f x) (g x) (h x)) :=
  (citedPolyBound_polyB c (PolyB.add (PolyB.add hf hg) hh)).mono fun _ => hT _ _ _

end CitedPolyB

/-- A polynomial bound `A (x + 1)^e` is a cited bound with a constant at least `2`. -/
theorem socleCost_le_citedPolyBound {A e x y : ℕ} (h : y ≤ A * (x + 1) ^ e) :
    y ≤ citedPolyBound (max 1 (max (max 2 A) e)) x :=
  PnsW.le_citedPolyBound_of_le (h.trans (Nat.mul_le_mul_right _ (le_max_right 2 A)))

/-- The constant of `socleCost_le_citedPolyBound` is at least `2`. -/
theorem socleCost_two_le (A e : ℕ) : 2 ≤ max 1 (max (max 2 A) e) :=
  le_trans (le_max_left 2 A) (le_trans (le_max_left _ e) (le_max_right 1 _))

/-- A bound `PolyB` in the sum of two arguments is a cited bound with a constant `≥ 2`. -/
theorem socleCost_exists_cited₂ {T : ℕ → ℕ → ℕ}
    (h : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => T q.1 q.2)) :
    ∃ c, 2 ≤ c ∧ ∀ a b, T a b ≤ citedPolyBound c (a + b) := by
  obtain ⟨A, e, hAe⟩ := h
  exact ⟨_, socleCost_two_le A e, fun a b => socleCost_le_citedPolyBound (hAe (a, b))⟩

/-- The first coordinate is polynomial in the sum. -/
theorem socleCost_fst_polyB : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => q.1) :=
  PolyB.of_le_size fun _ => Nat.le_add_right _ _

/-- The second coordinate is polynomial in the sum. -/
theorem socleCost_snd_polyB : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => q.2) :=
  PolyB.of_le_size fun _ => Nat.le_add_left _ _

section PolyBLemmas

variable {α : Type*} {sz : SizeFun α} {O : MembershipOracle} {p : PNSFn}

/-! ### `SsubW` -/

/-- `SsubW.lenB` is `PolyB`. -/
@[fun_prop]
theorem SsubW.lenB_polyB {n : α → ℕ} (hn : PolyB sz n) : PolyB sz (fun x => SsubW.lenB (n x)) := by
  unfold SsubW.lenB; fun_prop

/-- `SsubW.iterB` is `PolyB` for a test with a cited polynomial bound. -/
theorem SsubW.iterB_polyB (P : PnsFnCodeW p) (C : MembershipCode O) {cP : ℕ}
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) {n A : α → ℕ} (hn : PolyB sz n)
    (hA : PolyB sz A) : PolyB sz (fun x => SsubW.iterB P C (n x) (A x)) := by
  have h1 := socleCost_polyB_of_cited₂ hP hn hA
  unfold SsubW.iterB; fun_prop

/-- `SsubW.time` is `PolyB` for a test with a cited polynomial bound. -/
theorem SsubW.time_polyB (P : PnsFnCodeW p) (C : MembershipCode O) {cP : ℕ}
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) {n a : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) : PolyB sz (fun x => SsubW.time P C (n x) (a x)) := by
  have h1 := SsubW.iterB_polyB P C hP hn
    (show PolyB sz fun x => max (a x) (n x * n x) by fun_prop)
  unfold SsubW.time; fun_prop

/-! ### `AnyEqW`, `ScanW`, `ConjSubsW` -/

/-- `AnyEqW.bodyTime` is `PolyB`. -/
@[fun_prop]
theorem AnyEqW.bodyTime_polyB (C : MembershipCode O) {N a : α → ℕ} (hN : PolyB sz N)
    (ha : PolyB sz a) : PolyB sz (fun x => AnyEqW.bodyTime C (N x) (a x)) := by
  unfold AnyEqW.bodyTime; fun_prop

/-- `AnyEqW.time` is `PolyB`. -/
@[fun_prop]
theorem AnyEqW.time_polyB (C : MembershipCode O) {N l a : α → ℕ} (hN : PolyB sz N)
    (hl : PolyB sz l) (ha : PolyB sz a) : PolyB sz (fun x => AnyEqW.time C (N x) (l x) (a x)) := by
  unfold AnyEqW.time; fun_prop

/-- `ScanW.candT` is `PolyB`. -/
@[fun_prop]
theorem ScanW.candT_polyB (C : MembershipCode O) {n l a : α → ℕ} (hn : PolyB sz n)
    (hl : PolyB sz l) (ha : PolyB sz a) : PolyB sz (fun x => ScanW.candT C (n x) (l x) (a x)) := by
  unfold ScanW.candT; fun_prop

/-- `ScanW.time` is `PolyB`. -/
@[fun_prop]
theorem ScanW.time_polyB (C : MembershipCode O) {n l s a : α → ℕ} (hn : PolyB sz n)
    (hl : PolyB sz l) (hs : PolyB sz s) (ha : PolyB sz a) :
    PolyB sz (fun x => ScanW.time C (n x) (l x) (s x) (a x)) := by
  unfold ScanW.time; fun_prop

/-- `ConjSubsW.roundB` is `PolyB`. -/
@[fun_prop]
theorem ConjSubsW.roundB_polyB (C : MembershipCode O) {n s a : α → ℕ} (hn : PolyB sz n)
    (hs : PolyB sz s) (ha : PolyB sz a) :
    PolyB sz (fun x => ConjSubsW.roundB C (n x) (s x) (a x)) := by
  unfold ConjSubsW.roundB; fun_prop

/-- `ConjSubsW.time` is `PolyB`. -/
@[fun_prop]
theorem ConjSubsW.time_polyB (C : MembershipCode O) {n s a : α → ℕ} (hn : PolyB sz n)
    (hs : PolyB sz s) (ha : PolyB sz a) :
    PolyB sz (fun x => ConjSubsW.time C (n x) (s x) (a x)) := by
  unfold ConjSubsW.time; fun_prop

/-! ### `FlattenW` -/

/-- `FlattenW.time` is `PolyB`. -/
@[fun_prop]
theorem FlattenW.time_polyB {l a : α → ℕ} (hl : PolyB sz l) (ha : PolyB sz a) :
    PolyB sz (fun x => FlattenW.time (l x) (a x)) := by
  unfold FlattenW.time; fun_prop

/-- `FlattenW.alloc` is `PolyB`. -/
@[fun_prop]
theorem FlattenW.alloc_polyB {l a : α → ℕ} (hl : PolyB sz l) (ha : PolyB sz a) :
    PolyB sz (fun x => FlattenW.alloc (l x) (a x)) := by
  unfold FlattenW.alloc FlattenW.stepB; fun_prop

/-! ### `SfLoopW` -/

variable (C : MembershipCode O) (P : PnsFnCodeW p) (Z : CentralizerCodeW O) {cP cZ : ℕ}

/-- `SfLoopW.stepT` is `PolyB` for a test and a centralizer code with cited polynomial bounds. -/
theorem SfLoopW.stepT_polyB (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) {n s A Ac : α → ℕ}
    (hn : PolyB sz n) (hs : PolyB sz s) (hA : PolyB sz A) (hAc : PolyB sz Ac) :
    PolyB sz (fun x => SfLoopW.stepT C P Z (n x) (s x) (A x) (Ac x)) := by
  have h1 := SsubW.time_polyB P C hP hn hA
  have h2 := socleCost_polyB_of_cited₃ hZ hn hA
    (show PolyB sz fun x => (n x * n x + 1) * A x by fun_prop)
  unfold SfLoopW.stepT; fun_prop

/-- `SfLoopW.iterB` is `PolyB`. -/
theorem SfLoopW.iterB_polyB (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) {n s A Ac : α → ℕ}
    (hn : PolyB sz n) (hs : PolyB sz s) (hA : PolyB sz A) (hAc : PolyB sz Ac) :
    PolyB sz (fun x => SfLoopW.iterB C P Z (n x) (s x) (A x) (Ac x)) := by
  have h1 := SfLoopW.stepT_polyB C P Z hP hZ hn hs hA hAc
  unfold SfLoopW.iterB; fun_prop

/-- **`SfLoopW.time` is `PolyB`.** -/
theorem SfLoopW.time_polyB (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) {n s : α → ℕ}
    (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun x => SfLoopW.time C P Z (n x) (s x)) := by
  have h1 := SfLoopW.iterB_polyB C P Z hP hZ hn hs
    (show PolyB sz fun x => SfLoopW.genB (n x) (s x) by fun_prop)
    (show PolyB sz fun x => SfLoopW.facB (n x) by fun_prop)
  unfold SfLoopW.time; fun_prop

/-! ### `SocleW` -/

variable (R : RadImagesCodeW O) {cR : ℕ}

/-- `SocleW.mainT` is `PolyB`. -/
theorem SocleW.mainT_polyB (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) {N g : α → ℕ} (hN : PolyB sz N)
    (hg : PolyB sz g) : PolyB sz (fun x => SocleW.mainT C P Z R (N x) (g x)) := by
  have h1 := socleCost_polyB_of_cited₂ hR hN hg
  have h2 := SfLoopW.time_polyB C P Z hP hZ hN hg
  unfold SocleW.mainT; fun_prop

/-- **`SocleW.time` is `PolyB`.** -/
theorem SocleW.time_polyB (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) {N g : α → ℕ} (hN : PolyB sz N)
    (hg : PolyB sz g) : PolyB sz (fun x => SocleW.time C P Z R (N x) (g x)) := by
  have h1 := SocleW.mainT_polyB C P Z R hP hZ hR hN hg
  unfold SocleW.time; fun_prop

end PolyBLemmas

/-! ### Certificates -/

section Certificates

variable {O : MembershipOracle} {p : PNSFn}
variable (C : MembershipCode O) (P : PnsFnCodeW p) (Z : CentralizerCodeW O) {cP cZ : ℕ}

/-- **The socle factors within a cited polynomial bound** (the bound `time` of `sfCodeW C P Z hp`),
for a simplicity test and a centralizer code with cited polynomial bounds. -/
theorem SfLoopW.exists_time_le (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) :
    ∃ c, 2 ≤ c ∧ ∀ d s, SfLoopW.time C P Z d s ≤ citedPolyBound c (d + s) :=
  socleCost_exists_cited₂ (SfLoopW.time_polyB C P Z hP hZ socleCost_fst_polyB socleCost_snd_polyB)

variable (R : RadImagesCodeW O) {cR : ℕ}

/-- **The certificate of P15(i)**: `SocleW.time C P Z R N g ≤ citedPolyBound c (N + g + k)` for a
constant `c ≥ 2`, for a simplicity test, a centralizer code and a radical-chain code with cited
polynomial bounds. -/
theorem SocleW.exists_time_le (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    ∃ c, 2 ≤ c ∧ ∀ N g k, SocleW.time C P Z R N g ≤ citedPolyBound c (N + g + k) := by
  obtain ⟨c, hc, h⟩ := socleCost_exists_cited₂
    (SocleW.time_polyB C P Z R hP hZ hR socleCost_fst_polyB socleCost_snd_polyB)
  exact ⟨c, hc, fun N g k => (h N g).trans (citedPolyBound_le_of_le c (Nat.le_add_right _ _))⟩

/-- **The code of P15(i) for `K = Rad G`** with the constant chosen from the certificate
`SocleW.exists_time_le`. -/
noncomputable def SocleW.socleCode (hp : PnsSizeOK p) (hspec : PNSSpec p)
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    QuotientSocleCode (kl90SocleOracleOf O p hspec) :=
  SocleW.socleCodeOf C P Z R hp hspec (SocleW.exists_time_le C P Z R hP hZ hR).choose
    (SocleW.exists_time_le C P Z R hP hZ hR).choose_spec.1
    (SocleW.exists_time_le C P Z R hP hZ hR).choose_spec.2

/-- **One fixed program**: the code of `SocleW.socleCode` is `SocleW.program C P Z R`. -/
theorem SocleW.socleCode_code (hp : PnsSizeOK p) (hspec : PNSSpec p)
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    (SocleW.socleCode C P Z R hp hspec hP hZ hR).code = SocleW.program C P Z R := rfl

end Certificates

/-! ### Luks's test -/

section Luks

variable {O : MembershipOracle} (Rd : PnsRoundCode O) (C : MembershipCode O)

/-- **Luks's test within a cited polynomial bound** (the bound of `pnsFnCodeOf Rd C`), for a round
code with a polynomial bound. -/
theorem pnsFnCodeOf_exists_time_le
    (hRd : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => Rd.time q.1 q.2)) :
    ∃ c, ∀ m s, (pnsFnCodeOf Rd C).time m s ≤ citedPolyBound c (m + s) :=
  PnsW.exists_pnsTimeB_le Rd C hRd

/-- **The socle factors with Luks's test within a cited polynomial bound**: the bound of
`sfCodeW C (pnsFnCodeOf Rd C) Z (pnsSizeOK_pnsFn O)`, the code of `kl90SocleFactors O`. -/
theorem SfLoopW.exists_time_le_pns (Z : CentralizerCodeW O) {cZ : ℕ}
    (hRd : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => Rd.time q.1 q.2))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) :
    ∃ c, 2 ≤ c ∧ ∀ d s, SfLoopW.time C (pnsFnCodeOf Rd C) Z d s ≤ citedPolyBound c (d + s) :=
  SfLoopW.exists_time_le C (pnsFnCodeOf Rd C) Z
    (pnsFnCodeOf_exists_time_le Rd C hRd).choose_spec hZ

/-- **The code of `kl90SocleOracle O hFT hS`** ([KL90, P15(i)] for `K = Rad G`, Luks's test): the
program `SocleW.program C (pnsFnCodeOf Rd C) Z R`, for a round code `Rd` with a polynomial bound and
a centralizer code `Z`, a radical-chain code `R` with cited polynomial bounds. -/
noncomputable def SocleW.kl90SocleCode (Z : CentralizerCodeW O) (R : RadImagesCodeW O)
    (hFT : FeitThompson) (hS : SchreierConjecture) {cZ cR : ℕ}
    (hRd : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => Rd.time q.1 q.2))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    QuotientSocleCode (kl90SocleOracle O hFT hS) :=
  SocleW.socleCode C (pnsFnCodeOf Rd C) Z R (pnsSizeOK_pnsFn O) (pnsFn_spec O hFT hS)
    (pnsFnCodeOf_exists_time_le Rd C hRd).choose_spec hZ hR

/-- **One fixed program**: the code of `SocleW.kl90SocleCode` is
`SocleW.program C (pnsFnCodeOf Rd C) Z R`. -/
theorem SocleW.kl90SocleCode_code (Z : CentralizerCodeW O) (R : RadImagesCodeW O)
    (hFT : FeitThompson) (hS : SchreierConjecture) {cZ cR : ℕ}
    (hRd : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => Rd.time q.1 q.2))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    (SocleW.kl90SocleCode Rd C Z R hFT hS hRd hZ hR).code =
      SocleW.program C (pnsFnCodeOf Rd C) Z R := rfl

end Luks

end ShortestVectorLIP.WordRAM.KL90W
