import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval

/-!
# Removing the solvable radical on the word RAM, part 4: the radical generators

Continuation of `WordRAM/Groups/RadicalRemoval.lean` (Lemma 9). This part computes the images of
the radical generators `radicalGens O P16 S` (`Algorithm/RadicalRemoval.lean`):

* `RadicalGensW` (`66 + (CP.r + CM.r)` registers; `SLPEvalPerm` in the bank `32, …, 65`, the cited
  codes `CP : QuotientSolvableRadicalCode P16` and `CM : MembershipCode O` sharing the bank
  `66, …`): from `S.map permOf3` and `S.map permOf2` (`PermListAt`), it calls [KL90, P16(i)] on
  `S.map permOf3` with trivial `K` (an empty list), then for each returned permutation `π` the
  membership code on `(S.map permOf3, π)`; when a program `P` is returned it evaluates `P` on
  `S.map permOf2` (`SLPEvalPerm`) and records `π` and the value. The two output lists are
  `(radicalGens O P16 S).map permOf3` and `(radicalGens O P16 S).map permOf2`
  (`map_permOf3_radicalGens_eq`, `map_permOf2_radicalGens_eq`).

The integer matrices `radicalGens O P16 S` themselves are not materialized: the membership
programs may contain `inv` instructions, and `GLListAt` stores no inverses; all later uses of the
radical in `removeRadical` (its reductions modulo 3, `combPerm`, the stabilizer tests) go through
these two images (`Mat3OfPermW`, `CombElemW`).

Hazard (`docs/BIGNUM_BRIEF.md`): the two output arrays are reserved after the call of P16 and
filled with the sentinel `2^w - 1` before the first membership call; each pointer is stored into a
cell still holding the sentinel, so every representation valid below the current frontier is kept
(`permAt_congr_sent`, `permListAt_congr_sent`). The membership output is consumed by `SLPEvalPerm`
before any such store. No numbered lemma of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RadicalRemovalW

namespace RadicalGensW

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-! #### Level F -/

/-- The recorded pairs after the first `k` permutations returned by P16: each kept permutation `π`
with the value of its membership program on the second list of generators. -/
def pairsF (O : MembershipOracle) {N M : ℕ} (S3 : List (Equiv.Perm (Fin N)))
    (S2 : List (Equiv.Perm (Fin M))) (RP : List (Equiv.Perm (Fin N))) (k : ℕ) :
    List (Equiv.Perm (Fin N) × Equiv.Perm (Fin M)) :=
  (RP.take k).filterMap fun π => (O.run S3 π).map fun p => (π, SLP.eval S2 p)

/-- One more permutation. -/
theorem pairsF_succ (O : MembershipOracle) {N M : ℕ} (S3 : List (Equiv.Perm (Fin N)))
    (S2 : List (Equiv.Perm (Fin M))) (RP : List (Equiv.Perm (Fin N))) {k : ℕ}
    (hk : k < RP.length) :
    pairsF O S3 S2 RP (k + 1) = pairsF O S3 S2 RP k ++
      ((O.run S3 RP[k]).map fun p => (RP[k], SLP.eval S2 p)).toList := by
  unfold pairsF
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  congr 1

/-- At most one pair per permutation. -/
theorem length_pairsF_le (O : MembershipOracle) {N M : ℕ} (S3 : List (Equiv.Perm (Fin N)))
    (S2 : List (Equiv.Perm (Fin M))) (RP : List (Equiv.Perm (Fin N))) (k : ℕ) :
    (pairsF O S3 S2 RP k).length ≤ k := by
  unfold pairsF
  calc _ ≤ (RP.take k).length := List.length_filterMap_le _ _
    _ ≤ k := by simp

/-- **The first components** of all pairs are the permutations of the radical generators. -/
theorem map_fst_pairsF (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) :
    (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S)
      (radicalPerms P16 S).length).map Prod.fst = (radicalGens O P16 S).map permOf3 := by
  rw [RadicalF.map_permOf3_radicalGens_eq, pairsF, List.take_length, List.map_filterMap]
  refine List.filterMap_congr fun π _ => ?_
  cases O.run (S.map permOf3) π <;> rfl

/-- **The second components** of all pairs are the permutations of `M/2M` of the radical
generators. -/
theorem map_snd_pairsF (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) :
    (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S)
      (radicalPerms P16 S).length).map Prod.snd = (radicalGens O P16 S).map permOf2 := by
  rw [RadicalF.map_permOf2_radicalGens_eq, pairsF, List.take_length, List.map_filterMap]
  refine List.filterMap_congr fun π _ => ?_
  cases O.run (S.map permOf3) π <;> rfl

/-! #### Registers -/

section Regs

variable {CP : QuotientSolvableRadicalCode P16} {CM : MembershipCode O}

/-- The shared bank of the cited codes: register `j` is register `66 + j`. -/
abbrev pb (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (j : Fin CP.r) :
    Fin (66 + (CP.r + CM.r)) := ⟨66 + j.val, by omega⟩
/-- The shared bank of the cited codes, for the membership code. -/
abbrev mb (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (j : Fin CM.r) :
    Fin (66 + (CP.r + CM.r)) := ⟨66 + j.val, by omega⟩
/-- The bank of `SLPEvalPerm`. -/
abbrev eb (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (j : Fin 34) :
    Fin (66 + (CP.r + CM.r)) := ⟨32 + j.val, by omega⟩

/-- Input: `S.map permOf3` (`PermListAt`; preserved). -/
abbrev p3 : Fin (66 + (CP.r + CM.r)) := ⟨0, by omega⟩
/-- Input: `S.map permOf2` (`PermListAt`; preserved). -/
abbrev p2 : Fin (66 + (CP.r + CM.r)) := ⟨1, by omega⟩
/-- Input: the degree `2^d` of the second list (preserved). -/
abbrev n2r : Fin (66 + (CP.r + CM.r)) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (66 + (CP.r + CM.r)) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (66 + (CP.r + CM.r)) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (66 + (CP.r + CM.r)) := ⟨5, by omega⟩
/-- Output: the address of the first list. -/
abbrev r3 : Fin (66 + (CP.r + CM.r)) := ⟨6, by omega⟩
/-- Output: the address of the second list. -/
abbrev r2 : Fin (66 + (CP.r + CM.r)) := ⟨7, by omega⟩
/-- The number of recorded pairs. -/
abbrev cnt : Fin (66 + (CP.r + CM.r)) := ⟨8, by omega⟩
/-- The address of the empty list. -/
abbrev pE : Fin (66 + (CP.r + CM.r)) := ⟨9, by omega⟩
/-- The address of the output of P16. -/
abbrev rp : Fin (66 + (CP.r + CM.r)) := ⟨10, by omega⟩
/-- Its first pointer. -/
abbrev rp1 : Fin (66 + (CP.r + CM.r)) := ⟨11, by omega⟩
/-- Its length. -/
abbrev n : Fin (66 + (CP.r + CM.r)) := ⟨12, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (66 + (CP.r + CM.r)) := ⟨13, by omega⟩
/-- The first pointer cell of the first list. -/
abbrev r31 : Fin (66 + (CP.r + CM.r)) := ⟨14, by omega⟩
/-- The first pointer cell of the second list. -/
abbrev r21 : Fin (66 + (CP.r + CM.r)) := ⟨15, by omega⟩
/-- The current permutation (pointer). -/
abbrev t : Fin (66 + (CP.r + CM.r)) := ⟨16, by omega⟩
/-- Address scratch. -/
abbrev a : Fin (66 + (CP.r + CM.r)) := ⟨17, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (66 + (CP.r + CM.r)) := ⟨18, by omega⟩
/-- Constant one. -/
abbrev one : Fin (66 + (CP.r + CM.r)) := ⟨19, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (66 + (CP.r + CM.r)) := ⟨20, by omega⟩
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin (66 + (CP.r + CM.r)) := ⟨21, by omega⟩
/-- The end of the reserved cells. -/
abbrev lim : Fin (66 + (CP.r + CM.r)) := ⟨22, by omega⟩
/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg : Fin (66 + (CP.r + CM.r)) := ⟨44, by omega⟩
/-- Bank register `SLPEvalPerm.pp`. -/
abbrev ePp : Fin (66 + (CP.r + CM.r)) := ⟨45, by omega⟩
/-- Bank register `SLPEvalPerm.nn`. -/
abbrev eNn : Fin (66 + (CP.r + CM.r)) := ⟨46, by omega⟩
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr : Fin (66 + (CP.r + CM.r)) := ⟨47, by omega⟩
/-- Bank register `SLPEvalPerm.res`. -/
abbrev eRes : Fin (66 + (CP.r + CM.r)) := ⟨48, by omega⟩

end Regs

section Roles

variable {CP : QuotientSolvableRadicalCode P16} {CM : MembershipCode O}

/-- Bank register `CP.pG`. -/
abbrev qG : Fin (66 + (CP.r + CM.r)) := pb CP CM CP.pG
/-- Bank register `CP.pK`. -/
abbrev qK : Fin (66 + (CP.r + CM.r)) := pb CP CM CP.pK
/-- Bank register `CP.beta`. -/
abbrev qBeta : Fin (66 + (CP.r + CM.r)) := pb CP CM CP.beta
/-- Bank register `CP.half`. -/
abbrev qHalf : Fin (66 + (CP.r + CM.r)) := pb CP CM CP.half
/-- Bank register `CP.frontier`. -/
abbrev qFr : Fin (66 + (CP.r + CM.r)) := pb CP CM CP.frontier
/-- Bank register `CP.res`. -/
abbrev qRes : Fin (66 + (CP.r + CM.r)) := pb CP CM CP.res
/-- Bank register `CM.pS`. -/
abbrev mS : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.pS
/-- Bank register `CM.pg`. -/
abbrev mG : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.pg
/-- Bank register `CM.beta`. -/
abbrev mBeta : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.beta
/-- Bank register `CM.half`. -/
abbrev mHalf : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.half
/-- Bank register `CM.frontier`. -/
abbrev mFr : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.frontier
/-- Bank register `CM.flag`. -/
abbrev mFlag : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.flag
/-- Bank register `CM.res`. -/
abbrev mRes : Fin (66 + (CP.r + CM.r)) := mb CP CM CM.res

end Roles

theorem pb_injective (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    (pb CP CM).Injective := fun a b h => Fin.ext (by
  have := congrArg Fin.val h; simp only at this; omega)

theorem mb_injective (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    (mb CP CM).Injective := fun a b h => Fin.ext (by
  have := congrArg Fin.val h; simp only at this; omega)

theorem eb_injective (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    (eb CP CM).Injective := fun a b h => Fin.ext (by
  have := congrArg Fin.val h; simp only at this; omega)

/-- The roles of P16 are distinct registers in the bank. -/
theorem qroles (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    qG (CP := CP) (CM := CM) ≠ qK ∧ qG (CP := CP) (CM := CM) ≠ qBeta ∧
      qG (CP := CP) (CM := CM) ≠ qHalf ∧ qG (CP := CP) (CM := CM) ≠ qFr ∧
      qK (CP := CP) (CM := CM) ≠ qBeta ∧ qK (CP := CP) (CM := CM) ≠ qHalf ∧
      qK (CP := CP) (CM := CM) ≠ qFr ∧ qBeta (CP := CP) (CM := CM) ≠ qHalf ∧
      qBeta (CP := CP) (CM := CM) ≠ qFr ∧ qHalf (CP := CP) (CM := CM) ≠ qFr := by
  have hnd := CP.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -, -⟩ := hnd
  have inj := pb_injective CP CM
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- The roles of the membership code are distinct registers in the bank. -/
theorem mroles (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    mS (CP := CP) (CM := CM) ≠ mG ∧ mS (CP := CP) (CM := CM) ≠ mBeta ∧
      mS (CP := CP) (CM := CM) ≠ mHalf ∧ mS (CP := CP) (CM := CM) ≠ mFr ∧
      mG (CP := CP) (CM := CM) ≠ mBeta ∧ mG (CP := CP) (CM := CM) ≠ mHalf ∧
      mG (CP := CP) (CM := CM) ≠ mFr ∧ mBeta (CP := CP) (CM := CM) ≠ mHalf ∧
      mBeta (CP := CP) (CM := CM) ≠ mFr ∧ mHalf (CP := CP) (CM := CM) ≠ mFr := by
  have hnd := CM.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -, -⟩ := hnd
  have inj := mb_injective CP CM
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-! #### Program -/

/-- Fill the cell `fl` with the sentinel. -/
def fillBody (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := .loop (.lt fl lim) (fillBody CP CM)

/-- The setup: constants and the sentinel, the empty list, the call of P16 on `S.map permOf3` and
the empty list, the two output arrays (reserved after the call) filled with the sentinel. -/
def setup (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := ram[
  one ← #1; zero ← #0; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one; pE ← frontier; *pE ← zero; frontier ← pE + one;
  qG ← p3; qK ← pE; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪CP.code.rename (pb CP CM)⟫; rp ← qRes; frontier ← qFr; n ← *rp; rp1 ← rp + one;
  r3 ← frontier; r31 ← r3 + one; r2 ← r31 + n; r21 ← r2 + one; lim ← r21 + n; frontier ← lim;
  fl ← r3; ⟪fillLoop CP CM⟫; cnt ← #0; kk ← #0 ]

/-- Record the permutation and the value of its program. -/
def record (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := ram[
  ePg ← p2; ePp ← mRes; eNn ← n2r; eFr ← frontier;
  ⟪SLPEvalPerm.program.rename (eb CP CM)⟫; frontier ← eFr; a ← r31 + cnt; *a ← t;
  a ← r21 + cnt; *a ← eRes; cnt ← cnt + one ]

/-- One permutation returned by P16: the membership test, and the record if it succeeds. -/
def body (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := ram[
  t ← rp1 + kk; t ← *t; mS ← p3; mG ← t; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪CM.code.rename (mb CP CM)⟫; frontier ← mFr;
  if mFlag = one then [ ⟪record CP CM⟫ ] else [ t ← t ]; kk ← kk + one ]

/-- All permutations returned by P16. -/
def loop (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := .loop (.lt kk n) (body CP CM)

/-- **The radical generators as permutations** (refines `(radicalGens O P16 S).map permOf3` and
`(radicalGens O P16 S).map permOf2`). -/
def program (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (66 + (CP.r + CM.r)) := ram[ ⟪setup CP CM⟫; ⟪loop CP CM⟫; *r3 ← cnt; *r2 ← cnt ]

/-- The bound of P16, for `s` generators of degree `3^D`. -/
def T16 (CP : QuotientSolvableRadicalCode P16) (D s : ℕ) : ℕ := citedPolyBound CP.c (3 ^ D + s)

/-- The bound of the membership code. -/
def Tm (CM : MembershipCode O) (D s : ℕ) : ℕ := citedPolyBound CM.c (3 ^ D + s)

/-- The instruction bound of one permutation. -/
def iterTime (CM : MembershipCode O) (D s : ℕ) : ℕ :=
  Tm CM D s + SLPEvalPerm.time (2 ^ D) (Tm CM D s) + 30

/-- The cells allocated by one permutation. -/
def iterAlloc (CM : MembershipCode O) (D s : ℕ) : ℕ :=
  Tm CM D s + SLPEvalPerm.alloc (2 ^ D) (Tm CM D s)

/-- The instruction bound, for `s` generators of degree `3^D` (and `2^D`). -/
def time (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (D s : ℕ) : ℕ :=
  T16 CP D s * (iterTime CM D s + 12) + T16 CP D s + 60

/-- The cells allocated. -/
def alloc (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (D s : ℕ) : ℕ :=
  4 + 3 * T16 CP D s + T16 CP D s * iterAlloc CM D s

/-- The size measure of the call of P16. -/
theorem permListsSize_pair_nil {N : ℕ} (L : List (Equiv.Perm (Fin N))) :
    permListsSize [L, []] = N + L.length := by
  simp [permListsSize]

/-- The size measure of a membership call. -/
theorem permListsSize_single {N : ℕ} (L : List (Equiv.Perm (Fin N))) :
    permListsSize [L] = N + L.length := by
  simp [permListsSize]

/-- **The state after the setup**: the output `RP` of P16 at `RP0` (valid below `R3`), the two
reserved arrays `[R3, R3 + 2 + 2 |RP|)` filled with the sentinel, the registers. -/
structure SetupPost (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (66 + (CP.r + CM.r))) {N : ℕ} (RP : List (Equiv.Perm (Fin N))) (f R3 RP0 D : ℕ)
    (y : Data (66 + (CP.r + CM.r))) : Prop where
  p3_eq : y.regs p3 = x.regs p3
  p2_eq : y.regs p2 = x.regs p2
  n2r_eq : y.regs n2r = 2 ^ D
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  vv_eq : y.regs vv = 2 ^ w - 1
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  rp1_eq : y.regs rp1 = RP0 + 1
  n_eq : y.regs n = RP.length
  r3_eq : y.regs r3 = R3
  r31_eq : y.regs r31 = R3 + 1
  r2_eq : y.regs r2 = R3 + 1 + RP.length
  r21_eq : y.regs r21 = R3 + 1 + RP.length + 1
  fr_eq : y.regs frontier = R3 + 1 + RP.length + 1 + RP.length
  cnt_eq : y.regs cnt = 0
  kk_eq : y.regs kk = 0
  rp : PermListAt w y.mem RP0 RP R3
  mem_lt : ∀ c < f, y.mem c = x.mem c
  sent : ∀ e, R3 ≤ e → e < R3 + 1 + RP.length + 1 + RP.length → y.mem e = 2 ^ w - 1
  f_le : f + 1 ≤ R3

set_option maxHeartbeats 2000000 in
/-- **The setup**: the sentinel, the empty list, the call of P16 (`QuotientSolvableRadicalCode`) on
`S.map permOf3` and `[]`, and the two output arrays filled with the sentinel. -/
theorem setup_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (66 + (CP.r + CM.r))) {D f : ℕ} {S : List (GL (Fin D) ℤ)}
    (hf : x.regs frontier = f) (hn2 : x.regs n2r = 2 ^ D) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS3 : PermListAt w x.mem (x.regs p3) (S.map permOf3) f)
    (hfit : Fits w (f + alloc CP CM D S.length)) :
    ∃ y, ExecWithin w (setup CP CM) x y
        (T16 CP D S.length + 4 * (2 + 2 * T16 CP D S.length) + 40) ∧
      ∃ R3 RP0, SetupPost CP CM w x (radicalPerms P16 S) f R3 RP0 D y ∧
        R3 ≤ f + 1 + T16 CP D S.length := by
  have hal : alloc CP CM D S.length = 4 + 3 * T16 CP D S.length +
      T16 CP D S.length * iterAlloc CM D S.length := rfl
  have hT16 : T16 CP D S.length = citedPolyBound CP.c (3 ^ D + S.length) := rfl
  have hRPl : (radicalPerms P16 S).length ≤ T16 CP D S.length := by
    have := CP.run_size (S.map permOf3) []
    rwa [permListsSize_pair_nil, List.length_map] at this
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles CP CM
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + alloc CP CM D S.length < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update x.mem f 0 := by subst hy₁; rfl
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by
    rw [em₁, Function.update_of_ne (by omega)]
  have hG : PermListAt w y₁.mem (y₁.regs qG) (S.map permOf3) (f + 1) := by
    have e : y₁.regs qG = x.regs p3 := by
      subst hy₁; wram_simp [d1.symm, d2.symm, d3.symm, d4.symm]
    rw [e]
    exact (hS3.mono_mem hm₁).mono (by omega)
  have hK : PermListAt w y₁.mem (y₁.regs qK) ([] : List (Equiv.Perm (Fin (3 ^ D)))) (f + 1) := by
    have e : y₁.regs qK = f := by subst hy₁; wram_simp [d5.symm, d6.symm, d7.symm]
    rw [e]
    refine ⟨by simp, by rw [em₁, Function.update_self]; rfl, fun k hk => absurd hk (by simp)⟩
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, hkeep₂, hframe₂⟩ :=
    CP.exec_rename (pb_injective CP CM) y₁ hw
      (by subst hy₁; wram_simp [d8.symm, d9.symm, hbeta])
      (by subst hy₁; wram_simp [d10.symm, hhalf])
      (by subst hy₁; wram_simp) hG hK
      (hfit.of_le (by rw [permListsSize_pair_nil, List.length_map, hal]; omega))
  rw [permListsSize_pair_nil, List.length_map] at hhi₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨R3, hR3⟩ : ∃ R, y₂.regs qFr = R := ⟨_, rfl⟩
  obtain ⟨RP0, hRP0⟩ : ∃ R, y₂.regs qRes = R := ⟨_, rfl⟩
  have hout₂' : PermListAt w y₂.mem RP0 (radicalPerms P16 S) R3 := by
    rw [← hR3, ← hRP0]; exact hout₂
  have hlo₂' : f + 1 ≤ R3 := by rw [← hR3]; exact hlo₂
  have hhi₂' : R3 ≤ f + 1 + T16 CP D S.length := by rw [← hR3]; exact hhi₂
  have hn₂ : y₂.mem RP0 = (radicalPerms P16 S).length := hout₂'.2.1
  have hRPf := hout₂'.1
  have k₂ : ∀ q : Fin (66 + (CP.r + CM.r)), q.val < 66 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k h => by have := congrArg Fin.val h; simp only at this; omega
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have y₂vv : y₂.regs vv = 2 ^ w - 1 := by rw [k₂ vv (by simp)]; subst hy₁; wram_simp
  have fR : Fits w (R3 + 1 + (radicalPerms P16 S).length + 1 + (radicalPerms P16 S).length) :=
    hfit.of_le (by omega)
  have fRP : Fits w (RP0 + 1) := hfit.of_le (by omega)
  wram_exec [hRP0, hR3, hn₂, y₂one]
  refine WP.name fun y₃ hy₃ => ?_
  set L := (radicalPerms P16 S).length with hL
  set LIM := R3 + 1 + L + 1 + L with hLIM
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hy₃fl : y₃.regs fl = R3 := by subst hy₃; wram_simp
  obtain ⟨y₄, hy₄, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody CP CM) (N := LIM) (T := 2)
    (fun c y => R3 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = LIM ∧ y.regs one = 1 ∧
      (∀ e, R3 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < R3 ∨ c ≤ e) → y.mem e = y₂.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₃.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₃fl]; omega)
    (by
      rw [hy₃fl]
      refine ⟨le_rfl, by subst hy₃; wram_simp [y₂vv], by subst hy₃; wram_simp,
        by subst hy₃; wram_simp [y₂one], fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => by rw [em₃], fun r _ => rfl⟩)
  rw [hy₃fl] at hy₄
  refine WP.of_execWithin hy₄ ?_
  wram_exec
  have r₄ : ∀ q : Fin (66 + (CP.r + CM.r)), q.val < 66 → q ≠ fl → q ≠ rp → q ≠ n → q ≠ rp1 →
      q ≠ r3 → q ≠ r31 → q ≠ r2 → q ≠ r21 → q ≠ lim → q ≠ frontier → y₄.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [gregs q h₁]
    subst hy₃
    rw [Data.set_regs_of_ne h₁, Data.set_regs_of_ne h₁₀, Data.set_regs_of_ne h₉,
      Data.set_regs_of_ne h₈, Data.set_regs_of_ne h₇, Data.set_regs_of_ne h₆,
      Data.set_regs_of_ne h₅, Data.set_regs_of_ne h₄, Data.set_regs_of_ne h₃,
      Data.set_regs_of_ne h₁₀, Data.set_regs_of_ne h₂, k₂ q hq]
  have hT' : citedPolyBound CP.c (permListsSize [S.map permOf3, []]) = T16 CP D S.length := by
    rw [permListsSize_pair_nil, List.length_map]; rfl
  refine ⟨by rw [hT']; omega, R3, RP0, ?_, hhi₂'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, by wram_simp,
    ?_, fun c hc => ?_, fun e he₁ he₂ => ?_, hlo₂'⟩
  · wram_simp; rw [r₄ p3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [d1.symm, d2.symm, d3.symm, d4.symm, d5.symm]
  · wram_simp; rw [r₄ p2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hn2]
  · wram_simp; rw [r₄ n2r (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hn2]
  · wram_simp; rw [r₄ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hbeta]
  · wram_simp; rw [r₄ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hhalf]
  · wram_simp [g₁]
  · wram_simp [g₃]
  · wram_simp; rw [r₄ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [gregs rp1 (by simp)]; subst hy₃; wram_simp
  · wram_simp; rw [gregs n (by simp)]; subst hy₃; wram_simp; omega
  · wram_simp; rw [gregs r3 (by simp)]; subst hy₃; wram_simp
  · wram_simp; rw [gregs r31 (by simp)]; subst hy₃; wram_simp
  · wram_simp; rw [gregs r2 (by simp)]; subst hy₃; wram_simp; omega
  · wram_simp; rw [gregs r21 (by simp)]; subst hy₃; wram_simp; omega
  · wram_simp; rw [gregs frontier (by simp)]; subst hy₃; wram_simp; omega
  · wram_simp
    exact hout₂'.mono_mem fun c hc => gmem c (Or.inl hc)
  · wram_simp
    rw [gmem c (Or.inl (by omega)), hmem₂ c (by omega), hm₁ c hc]
  · wram_simp
    exact gsent e he₁ he₂

/-- **Writing a sentinel cell keeps a permutation** below a fitting frontier. -/
theorem permAt_update_sent {w : ℕ} {m : ℕ → ℕ} {p F c v N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hF : Fits w F) (h : PermAt w m p σ F) (hc : m c = 2 ^ w - 1) :
    PermAt w (Function.update m c v) p σ F :=
  permAt_congr_sent hF h fun a ha => by
    rw [Function.update_of_ne (fun e => by subst e; omega)]

/-- **The invariant of the loop** before the permutation with index `k` returned by P16. -/
structure MInv (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (66 + (CP.r + CM.r))) {D : ℕ} (S : List (GL (Fin D) ℤ)) (f A R3 RP0 : ℕ)
    (m₀ : ℕ → ℕ) (k : ℕ) (y : Data (66 + (CP.r + CM.r))) : Prop where
  p3_eq : y.regs p3 = x.regs p3
  p2_eq : y.regs p2 = x.regs p2
  n2r_eq : y.regs n2r = 2 ^ D
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  vv_eq : y.regs vv = 2 ^ w - 1
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  rp1_eq : y.regs rp1 = RP0 + 1
  n_eq : y.regs n = (radicalPerms P16 S).length
  r3_eq : y.regs r3 = R3
  r31_eq : y.regs r31 = R3 + 1
  r2_eq : y.regs r2 = R3 + 1 + (radicalPerms P16 S).length
  r21_eq : y.regs r21 = R3 + 1 + (radicalPerms P16 S).length + 1
  kk_eq : y.regs kk = k
  k_le : k ≤ (radicalPerms P16 S).length
  cnt_eq : y.regs cnt =
    (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k).length
  mem_lo : ∀ c < R3, y.mem c = m₀ c
  fr_lo : R3 + 1 + (radicalPerms P16 S).length + 1 + (radicalPerms P16 S).length ≤
    y.regs frontier
  fr_hi : y.regs frontier + ((radicalPerms P16 S).length - k) * iterAlloc CM D S.length ≤ f + A
  recs : ∀ j (hj : j < (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k).length),
    PermAt w y.mem (y.mem (R3 + 1 + j))
        ((pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k)[j]).1
        (y.regs frontier) ∧
      PermAt w y.mem (y.mem (R3 + 1 + (radicalPerms P16 S).length + 1 + j))
        ((pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k)[j]).2
        (y.regs frontier)
  sent : ∀ j, (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k).length ≤ j →
    j < (radicalPerms P16 S).length →
      y.mem (R3 + 1 + j) = 2 ^ w - 1 ∧
        y.mem (R3 + 1 + (radicalPerms P16 S).length + 1 + j) = 2 ^ w - 1
  lsent : y.mem R3 = 2 ^ w - 1 ∧ y.mem (R3 + 1 + (radicalPerms P16 S).length) = 2 ^ w - 1

set_option maxHeartbeats 4000000 in
/-- **One permutation returned by P16**: the membership test (`MembershipCode`); when it returns a
program `P`, its value on `S.map permOf2` (`SLPEvalPerm`) and the two pointers, stored into cells
holding the sentinel. -/
theorem body_step (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) {x : Data (66 + (CP.r + CM.r))} {D f A R3 RP0 : ℕ} {S : List (GL (Fin D) ℤ)}
    {m₀ : ℕ → ℕ} (hS3 : PermListAt w x.mem (x.regs p3) (S.map permOf3) f)
    (hS2 : PermListAt w x.mem (x.regs p2) (S.map permOf2) f)
    (hm₀ : ∀ c < f, m₀ c = x.mem c) (hfR : f ≤ R3)
    (hrp : PermListAt w m₀ RP0 (radicalPerms P16 S) R3) (hfit : Fits w (f + A)) {k : ℕ}
    (y : Data (66 + (CP.r + CM.r))) (hy : MInv CP CM w x S f A R3 RP0 m₀ k y)
    (hk : k < (radicalPerms P16 S).length) :
    ∃ z, ExecWithin w (body CP CM) y z (iterTime CM D S.length) ∧
      MInv CP CM w x S f A R3 RP0 m₀ (k + 1) z := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := mroles CP CM
  set PR := pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k with hPR
  have hc : PR.length ≤ k := length_pairsF_le _ _ _ _ k
  have hRPf := hrp.1
  have hPk : PermAt w m₀ (m₀ (RP0 + 1 + k)) (radicalPerms P16 S)[k] R3 := hrp.2.2 k hk
  have hPkf := hPk.1
  have ht : y.mem (RP0 + 1 + k) = m₀ (RP0 + 1 + k) := hy.mem_lo _ (by omega)
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hflo := hy.fr_lo
  have hfhi := hy.fr_hi
  rw [hF] at hflo hfhi
  have e : (radicalPerms P16 S).length - k = (radicalPerms P16 S).length - (k + 1) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul] at hfhi
  have hTm : Tm CM D S.length = citedPolyBound CM.c (3 ^ D + S.length) := rfl
  have hTm' : citedPolyBound CM.c (permListsSize [S.map permOf3]) = Tm CM D S.length := by
    rw [permListsSize_single, List.length_map]; rfl
  have hIA : iterAlloc CM D S.length =
      Tm CM D S.length + SLPEvalPerm.alloc (2 ^ D) (Tm CM D S.length) := rfl
  have hFfit : Fits w F := hfit.of_le (by omega)
  have fk : Fits w (RP0 + 1 + k) := hfit.of_le (by omega)
  unfold body record
  wram_exec [hy.rp1_eq, hy.kk_eq, ht, hy.p3_eq, hy.beta_eq, hy.half_eq, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hS₁ : PermListAt w y₁.mem (y₁.regs mS) (S.map permOf3) F := by
    have e : y₁.regs mS = x.regs p3 := by
      subst hy₁; wram_simp [d1.symm, d2.symm, d3.symm, d4.symm]
    rw [e, em₁]
    exact (hS3.mono_mem fun c hc => by rw [hy.mem_lo c (by omega), hm₀ c hc]).mono (by omega)
  have hσ₁ : PermAt w y₁.mem (y₁.regs mG) (radicalPerms P16 S)[k] F := by
    have e : y₁.regs mG = m₀ (RP0 + 1 + k) := by
      subst hy₁; wram_simp [d5.symm, d6.symm, d7.symm]
    rw [e, em₁]
    exact (hPk.mono_mem fun c hc => hy.mem_lo c hc).mono (by omega)
  have hTI : Tm CM D S.length ≤ iterAlloc CM D S.length := by rw [hIA]; exact Nat.le_add_right _ _
  have hfitm : Fits w (F + citedPolyBound CM.c (permListsSize [S.map permOf3])) := by
    rw [hTm']
    exact hfit.of_le (by omega)
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    CM.exec_rename (mb_injective CP CM) y₁ hw
      (by subst hy₁; wram_simp [d8.symm, d9.symm, hy.beta_eq])
      (by subst hy₁; wram_simp [d10.symm, hy.half_eq])
      (by subst hy₁; wram_simp) hS₁ hσ₁ hfitm
  rw [hTm'] at hhi₂
  clear d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (66 + (CP.r + CM.r)), q.val < 66 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k h => by have := congrArg Fin.val h; simp only at this; omega
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFr = F' := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + Tm CM D S.length := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp [hy.one_eq]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by simp)]; subst hy₁; wram_simp [hy.kk_eq]
  have y₂t : y₂.regs t = m₀ (RP0 + 1 + k) := by rw [k₂ t (by simp)]; subst hy₁; wram_simp
  have hsucc := pairsF_succ O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) hk
  have own : ∀ q : Fin (66 + (CP.r + CM.r)), q.val < 32 → q ≠ t → q ≠ frontier → q ≠ kk →
      y₂.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    rw [k₂ q (by omega)]
    subst hy₁
    rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)), Data.set_regs_of_ne h₁,
      Data.set_regs_of_ne h₁]
  cases hrun : O.run (S.map permOf3) (radicalPerms P16 S)[k] with
  | none =>
    rw [hrun] at hout₂
    have hfl : y₂.regs mFlag = 0 := hout₂
    have hPR' : pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) (k + 1) = PR := by
      rw [hsucc, hrun]; simpa using hPR.symm
    have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
    wram_exec [hF₂, hfl, y₂one, y₂kk]
    refine ⟨by unfold iterTime; omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, by omega, ?_,
      fun c hc => ?_, by wram_simp; omega, by wram_simp; omega, fun j hj => ?_,
      fun j hj₁ hj₂ => ?_, ?_⟩
    · wram_simp; rw [own p3 (by simp) (by simp) (by simp) (by simp), hy.p3_eq]
    · wram_simp; rw [own p2 (by simp) (by simp) (by simp) (by simp), hy.p2_eq]
    · wram_simp; rw [own n2r (by simp) (by simp) (by simp) (by simp), hy.n2r_eq]
    · wram_simp; rw [own beta (by simp) (by simp) (by simp) (by simp), hy.beta_eq]
    · wram_simp; rw [own half (by simp) (by simp) (by simp) (by simp), hy.half_eq]
    · wram_simp; rw [own vv (by simp) (by simp) (by simp) (by simp), hy.vv_eq]
    · wram_simp [y₂one]
    · wram_simp; rw [own zero (by simp) (by simp) (by simp) (by simp), hy.zero_eq]
    · wram_simp; rw [own rp1 (by simp) (by simp) (by simp) (by simp), hy.rp1_eq]
    · wram_simp; rw [own n (by simp) (by simp) (by simp) (by simp), hy.n_eq]
    · wram_simp; rw [own r3 (by simp) (by simp) (by simp) (by simp), hy.r3_eq]
    · wram_simp; rw [own r31 (by simp) (by simp) (by simp) (by simp), hy.r31_eq]
    · wram_simp; rw [own r2 (by simp) (by simp) (by simp) (by simp), hy.r2_eq]
    · wram_simp; rw [own r21 (by simp) (by simp) (by simp) (by simp), hy.r21_eq]
    · wram_simp; rw [own cnt (by simp) (by simp) (by simp) (by simp), hy.cnt_eq, hPR']
    · wram_simp
      rw [m₂ c (by omega)]
      exact hy.mem_lo c hc
    · have key : ∀ (L' : List (Equiv.Perm (Fin (3 ^ D)) × Equiv.Perm (Fin (2 ^ D))))
          (e : L' = PR) (hj' : j < L'.length),
          PermAt w y.mem (y.mem (R3 + 1 + j)) (L'[j]).1 (y.regs frontier) ∧
            PermAt w y.mem (y.mem (R3 + 1 + (radicalPerms P16 S).length + 1 + j)) (L'[j]).2 (y.regs frontier) := by
        intro L' e hj'
        subst e
        exact hy.recs j hj'
      obtain ⟨h₁, h₂⟩ := key _ hPR' hj
      rw [hF] at h₁ h₂
      have hjPR : j < PR.length := hPR' ▸ hj
      have hj₁ : R3 + 1 + j < F := by omega
      have hj₂ : R3 + 1 + (radicalPerms P16 S).length + 1 + j < F := by omega
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [m₂ _ hj₁]
        exact ((h₁.mono_mem m₂).mono hlo₂')
      · wram_simp
        rw [m₂ _ hj₂]
        exact ((h₂.mono_mem m₂).mono hlo₂')
    · rw [hPR'] at hj₁
      obtain ⟨h₁, h₂⟩ := hy.sent j hj₁ hj₂
      exact ⟨by wram_simp; rw [m₂ _ (by omega)]; exact h₁, by wram_simp; rw [m₂ _ (by omega)]; exact h₂⟩
    · exact ⟨by wram_simp; rw [m₂ _ (by omega)]; exact hy.lsent.1,
        by wram_simp; rw [m₂ _ (by omega)]; exact hy.lsent.2⟩
  | some P =>
    rw [hrun] at hout₂
    obtain ⟨hfl, hP₂⟩ := hout₂
    have hfl' : y₂.regs mFlag = 1 := hfl
    have hP₂' : SLPAt y₂.mem (y₂.regs mRes) P F₂ := by rw [← hF₂]; exact hP₂
    have hPl : P.length ≤ Tm CM D S.length := by
      have := CM.run_size (S.map permOf3) _ P hrun
      rwa [hTm'] at this
    have hEA : SLPEvalPerm.alloc (2 ^ D) P.length ≤ SLPEvalPerm.alloc (2 ^ D) (Tm CM D S.length) := by
      unfold SLPEvalPerm.alloc
      have := Nat.mul_le_mul_right (2 ^ D + 1) hPl
      omega
    have hET : SLPEvalPerm.time (2 ^ D) P.length ≤ SLPEvalPerm.time (2 ^ D) (Tm CM D S.length) := by
      unfold SLPEvalPerm.time
      have := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime (2 ^ D) + 2) hPl
      omega
    wram_exec [hF₂, hfl', y₂one]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hS₃ : PermListAt w y₃.mem (y₃.regs ePg) (S.map permOf2) F₂ := by
      have e : y₃.regs ePg = x.regs p2 := by
        subst hy₃; wram_simp; rw [own p2 (by simp) (by simp) (by simp) (by simp), hy.p2_eq]
      rw [e, em₃]
      exact (hS2.mono_mem fun c hc => by
        rw [m₂ c (by omega), hy.mem_lo c (by omega), hm₀ c hc]).mono (by omega)
    obtain ⟨y₄, hy₄, hval₄, -, hlo₄, hhi₄, hmem₄, -, -, -, hframe₄⟩ :=
      SLPEvalPerm.exec_rename (eb CP CM) (eb_injective CP CM) hw y₃ (S := S.map permOf2)
        (P := P) (f := F₂) (N := 2 ^ D)
        (by show y₃.regs eFr = F₂; subst hy₃; wram_simp)
        (by show y₃.regs eNn = 2 ^ D; subst hy₃; wram_simp
            rw [own n2r (by simp) (by simp) (by simp) (by simp), hy.n2r_eq]) hS₃
        (by show SLPAt y₃.mem (y₃.regs ePp) P F₂; rw [em₃]; subst hy₃; wram_simp; exact hP₂')
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₄ ?_
    have k₄ : ∀ q : Fin (66 + (CP.r + CM.r)), (q.val < 32 ∨ 66 ≤ q.val) →
        y₄.regs q = y₃.regs q :=
      fun q hq => hframe₄ q fun k h => by have := congrArg Fin.val h; simp only at this; omega
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs eFr = F' := ⟨_, rfl⟩
    obtain ⟨VAL, hVAL⟩ : ∃ v, y₄.regs eRes = v := ⟨_, rfl⟩
    have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
    have hhi₄' : F₄ ≤ F₂ + SLPEvalPerm.alloc (2 ^ D) P.length := by rw [← hF₄]; exact hhi₄
    have hval₄' : PermAt w y₄.mem VAL (SLP.eval (S.map permOf2) P) F₄ := by
      rw [← hVAL, ← hF₄]; exact hval₄
    have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
    have y₄r31 : y₄.regs r31 = R3 + 1 := by
      rw [k₄ r31 (by simp)]; subst hy₃; wram_simp
      rw [own r31 (by simp) (by simp) (by simp) (by simp), hy.r31_eq]
    have y₄r21 : y₄.regs r21 = R3 + 1 + (radicalPerms P16 S).length + 1 := by
      rw [k₄ r21 (by simp)]; subst hy₃; wram_simp
      rw [own r21 (by simp) (by simp) (by simp) (by simp), hy.r21_eq]
    have y₄cnt : y₄.regs cnt = PR.length := by
      rw [k₄ cnt (by simp)]; subst hy₃; wram_simp
      rw [own cnt (by simp) (by simp) (by simp) (by simp), hy.cnt_eq]
    have y₄t : y₄.regs t = m₀ (RP0 + 1 + k) := by
      rw [k₄ t (by simp)]; subst hy₃; wram_simp [y₂t]
    have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₃; wram_simp [y₂one]
    have y₄kk : y₄.regs kk = k := by rw [k₄ kk (by simp)]; subst hy₃; wram_simp [y₂kk]
    have own₄ : ∀ q : Fin (66 + (CP.r + CM.r)), q.val < 32 → q ≠ t → q ≠ frontier → q ≠ kk →
        y₄.regs q = y.regs q := by
      intro q hq h₁ h₂ h₃
      rw [k₄ q (Or.inl hq)]
      subst hy₃
      rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
        Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
        Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)),
        Data.set_regs_of_ne (Fin.ne_of_val_ne (by simp; omega)), Data.set_regs_of_ne h₂]
      exact own q hq h₁ h₂ h₃
    set c := PR.length with hcdef
    have hc' : (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) k).length = c := rfl
    have hcL : c < (radicalPerms P16 S).length := by omega
    have hsent := hy.sent c le_rfl hcL
    have hs₁ : y₄.mem (R3 + 1 + c) = 2 ^ w - 1 := by
      rw [m₄ _ (by omega), m₂ _ (by omega)]; exact hsent.1
    have hs₂ : y₄.mem (R3 + 1 + (radicalPerms P16 S).length + 1 + c) = 2 ^ w - 1 := by
      rw [m₄ _ (by omega), m₂ _ (by omega)]; exact hsent.2
    have hPR' : pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) (k + 1) =
        PR ++ [((radicalPerms P16 S)[k], SLP.eval (S.map permOf2) P)] := by
      rw [hsucc, hrun]; rfl
    have fF₄ : Fits w F₄ := hfit.of_le (by omega)
    have fa₁ : Fits w (R3 + 1 + c) := hfit.of_le (by omega)
    have fa₂ : Fits w (R3 + 1 + (radicalPerms P16 S).length + 1 + c) := hfit.of_le (by omega)
    have fc₁ : Fits w (c + 1) := hfit.of_le (by omega)
    have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
    wram_exec [hF₄, y₄r31, y₄cnt, y₄t, y₄r21, hVAL, y₄one, y₄kk]
    -- the memory after the two stores
    set m' := Function.update (Function.update y₄.mem (R3 + 1 + c) (m₀ (RP0 + 1 + k)))
      (R3 + 1 + (radicalPerms P16 S).length + 1 + c) VAL with hm'
    have hm'₁ : ∀ e, e ≠ R3 + 1 + c → e ≠ R3 + 1 + (radicalPerms P16 S).length + 1 + c → m' e = y₄.mem e := fun e h₁ h₂ => by
      rw [hm', Function.update_of_ne h₂, Function.update_of_ne h₁]
    have keepP : ∀ {M : ℕ} {σ : Equiv.Perm (Fin M)} {p : ℕ}, PermAt w y₄.mem p σ F₄ →
        PermAt w m' p σ F₄ := fun h => by
      rw [hm']
      refine permAt_update_sent fF₄ (permAt_update_sent fF₄ h hs₁) ?_
      rw [Function.update_of_ne (by omega)]
      exact hs₂
    refine ⟨by unfold iterTime; omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, by omega, ?_,
      fun e he => ?_, ?_, ?_, fun j hj => ?_, fun j hj₁ hj₂ => ?_, ?_⟩
    · wram_simp; rw [own₄ p3 (by simp) (by simp) (by simp) (by simp), hy.p3_eq]
    · wram_simp; rw [own₄ p2 (by simp) (by simp) (by simp) (by simp), hy.p2_eq]
    · wram_simp; rw [own₄ n2r (by simp) (by simp) (by simp) (by simp), hy.n2r_eq]
    · wram_simp; rw [own₄ beta (by simp) (by simp) (by simp) (by simp), hy.beta_eq]
    · wram_simp; rw [own₄ half (by simp) (by simp) (by simp) (by simp), hy.half_eq]
    · wram_simp; rw [own₄ vv (by simp) (by simp) (by simp) (by simp), hy.vv_eq]
    · wram_simp [y₄one]
    · wram_simp; rw [own₄ zero (by simp) (by simp) (by simp) (by simp), hy.zero_eq]
    · wram_simp; rw [own₄ rp1 (by simp) (by simp) (by simp) (by simp), hy.rp1_eq]
    · wram_simp; rw [own₄ n (by simp) (by simp) (by simp) (by simp), hy.n_eq]
    · wram_simp; rw [own₄ r3 (by simp) (by simp) (by simp) (by simp), hy.r3_eq]
    · wram_simp [y₄r31]
    · wram_simp; rw [own₄ r2 (by simp) (by simp) (by simp) (by simp), hy.r2_eq]
    · wram_simp [y₄r21]
    · wram_simp; rw [hPR', List.length_append, List.length_singleton]
    · simp only [Data.set_mem, Data.write_mem]
      change m' e = m₀ e
      rw [hm'₁ e (by omega) (by omega), m₄ e (by omega), m₂ e (by omega)]
      exact hy.mem_lo e he
    · wram_simp; omega
    · wram_simp; omega
    · simp only [Data.set_mem, Data.write_mem,
        Data.set_regs_of_ne (show frontier ≠ kk by simp),
        Data.set_regs_of_ne (show frontier ≠ cnt by simp)]
      change PermAt w m' (m' (R3 + 1 + j)) _ F₄ ∧ PermAt w m' (m' (R3 + 1 + (radicalPerms P16 S).length + 1 + j)) _ F₄
      revert hj
      rw [hPR']
      intro hj
      rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · obtain ⟨h₁, h₂⟩ := hy.recs j hj'
        rw [hF] at h₁ h₂
        rw [List.getElem_append_left hj', hm'₁ _ (by omega) (by omega),
          hm'₁ _ (by omega) (by omega), m₄ _ (by omega), m₄ _ (by omega), m₂ _ (by omega),
          m₂ _ (by omega)]
        exact ⟨keepP (((h₁.mono_mem m₂).mono hlo₂').mono_mem m₄ |>.mono hlo₄'),
          keepP (((h₂.mono_mem m₂).mono hlo₂').mono_mem m₄ |>.mono hlo₄')⟩
      · subst hj'
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        refine ⟨?_, ?_⟩
        · rw [hm', Function.update_of_ne (by omega), Function.update_self]
          refine (hPk.mono_mem fun e he => ?_).mono (by omega)
          rw [← hm', hm'₁ e (by omega) (by omega), m₄ e (by omega), m₂ e (by omega)]
          exact hy.mem_lo e he
        · rw [hm', Function.update_self, ← hm']
          exact keepP hval₄'
    · simp only [Data.set_mem, Data.write_mem]
      change m' (R3 + 1 + j) = _ ∧ m' (R3 + 1 + (radicalPerms P16 S).length + 1 + j) = _
      rw [hPR', List.length_append, List.length_singleton] at hj₁
      obtain ⟨h₁, h₂⟩ := hy.sent j (by omega) hj₂
      rw [hm'₁ _ (by omega) (by omega), hm'₁ _ (by omega) (by omega), m₄ _ (by omega),
        m₄ _ (by omega), m₂ _ (by omega), m₂ _ (by omega)]
      exact ⟨h₁, h₂⟩
    · simp only [Data.set_mem, Data.write_mem]
      change m' R3 = _ ∧ m' (R3 + 1 + (radicalPerms P16 S).length) = _
      rw [hm'₁ _ (by omega) (by omega), hm'₁ _ (by omega) (by omega), m₄ _ (by omega),
        m₄ _ (by omega), m₂ _ (by omega), m₂ _ (by omega)]
      exact hy.lsent

set_option maxHeartbeats 2000000 in
/-- **The radical generators as permutations** (refines `(radicalGens O P16 S).map permOf3` and
`(radicalGens O P16 S).map permOf2` exactly). With `S.map permOf3` at `p3` and `S.map permOf2` at
`p2` (`PermListAt`) below the frontier `f`, `2^d` in `n2r`, `radix w` in `beta`, `w / 2` in
`half`, `w ≥ 2`, and `f + alloc CP CM d |S|` fitting a word, `program` calls [KL90, P16(i)]
(`QuotientSolvableRadicalCode`) on `S.map permOf3` and `[]`, then for each returned permutation
the membership code (`MembershipCode`) and, on success, `SLPEvalPerm` on `S.map permOf2`, exactly
as `radicalGens` does; it leaves the two lists at the addresses in `r3` and `r2` (`PermListAt`,
inside `[f, frontier)`), within `time CP CM d |S|` instructions. Memory below `f` and the input
registers are unchanged. -/
theorem exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (66 + (CP.r + CM.r))) {D f : ℕ} {S : List (GL (Fin D) ℤ)}
    (hf : x.regs frontier = f) (hn2 : x.regs n2r = 2 ^ D) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS3 : PermListAt w x.mem (x.regs p3) (S.map permOf3) f)
    (hS2 : PermListAt w x.mem (x.regs p2) (S.map permOf2) f)
    (hfit : Fits w (f + alloc CP CM D S.length)) :
    ∃ y, ExecWithin w (program CP CM) x y (time CP CM D S.length) ∧
      PermListAt w y.mem (y.regs r3) ((radicalGens O P16 S).map permOf3) (y.regs frontier) ∧
      PermListAt w y.mem (y.regs r2) ((radicalGens O P16 S).map permOf2) (y.regs frontier) ∧
      f ≤ y.regs r3 ∧ f ≤ y.regs r2 ∧ y.regs frontier ≤ f + alloc CP CM D S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs p3 = x.regs p3 ∧ y.regs p2 = x.regs p2 ∧
      y.regs n2r = 2 ^ D ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc CP CM D S.length = 4 + 3 * T16 CP D S.length +
      T16 CP D S.length * iterAlloc CM D S.length := rfl
  have hRPl : (radicalPerms P16 S).length ≤ T16 CP D S.length := by
    have := CP.run_size (S.map permOf3) []
    rwa [permListsSize_pair_nil, List.length_map] at this
  obtain ⟨y₁, hy₁, R3, RP0, hp₁, hR3⟩ := setup_exec CP CM hw x hf hn2 hbeta hhalf hS3 hfit
  have hpairs0 : pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S) 0 = [] := by
    simp [pairsF]
  have hLA : (radicalPerms P16 S).length * iterAlloc CM D S.length ≤
      T16 CP D S.length * iterAlloc CM D S.length := Nat.mul_le_mul_right _ hRPl
  have hI₀ : MInv CP CM w x S f (alloc CP CM D S.length) R3 RP0 y₁.mem 0 y₁ := by
    refine ⟨hp₁.p3_eq, hp₁.p2_eq, hp₁.n2r_eq, hp₁.beta_eq, hp₁.half_eq, hp₁.vv_eq, hp₁.one_eq,
      hp₁.zero_eq, hp₁.rp1_eq, hp₁.n_eq, hp₁.r3_eq, hp₁.r31_eq, hp₁.r2_eq, hp₁.r21_eq,
      hp₁.kk_eq, Nat.zero_le _, by rw [hp₁.cnt_eq, hpairs0]; rfl, fun c _ => rfl,
      by rw [hp₁.fr_eq], by rw [hp₁.fr_eq, Nat.sub_zero]; omega, fun j hj => ?_,
      fun j _ hj₂ => ⟨hp₁.sent _ (by omega) (by omega), hp₁.sent _ (by omega) (by omega)⟩,
      ⟨hp₁.sent _ le_rfl (by omega), hp₁.sent _ (by omega) (by omega)⟩⟩
    rw [hpairs0] at hj
    exact absurd hj (Nat.not_lt_zero _)
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := n)
    (body := body CP CM) (N := (radicalPerms P16 S).length) (T := iterTime CM D S.length)
    (fun k y => MInv CP CM w x S f (alloc CP CM D S.length) R3 RP0 y₁.mem k y)
    (fun y hy => hy.n_eq)
    (fun y hy hlt => by
      obtain ⟨z, hz, hz'⟩ := body_step CP CM hw hS3 hS2 (fun c hc => hp₁.mem_lt c hc)
        (by have := hp₁.f_le; omega) hp₁.rp hfit y hy hlt
      exact ⟨z, hz, hz', hz'.kk_eq.trans (by rw [hy.kk_eq])⟩)
    (by rw [hp₁.kk_eq]; exact Nat.zero_le _) (by rw [hp₁.kk_eq]; exact hI₀)
  rw [hp₁.kk_eq, Nat.sub_zero] at hy₂
  set PR := pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S)
    (radicalPerms P16 S).length with hPR
  have hPRl : PR.length ≤ (radicalPerms P16 S).length := length_pairsF_le _ _ _ _ _
  have hPRe : (pairsF O (S.map permOf3) (S.map permOf2) (radicalPerms P16 S)
      (radicalPerms P16 S).length).length = PR.length := rfl
  obtain ⟨F, hF⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  have hflo := hI₂.fr_lo
  have hfhi := hI₂.fr_hi
  rw [hF] at hflo hfhi
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hfhi
  have fF : Fits w F := hfit.of_le (by omega)
  have hs₁ := hI₂.lsent.1
  have hs₂ := hI₂.lsent.2
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  wram_exec [hI₂.r3_eq, hI₂.cnt_eq, hI₂.r2_eq]
  set m' := Function.update (Function.update y₂.mem R3 PR.length)
    (R3 + 1 + (radicalPerms P16 S).length) PR.length with hm'
  have hm'₁ : ∀ e, e ≠ R3 → e ≠ R3 + 1 + (radicalPerms P16 S).length → m' e = y₂.mem e :=
    fun e h₁ h₂ => by rw [hm', Function.update_of_ne h₂, Function.update_of_ne h₁]
  have keepP : ∀ {M : ℕ} {σ : Equiv.Perm (Fin M)} {p : ℕ}, PermAt w y₂.mem p σ F →
      PermAt w m' p σ F := fun h => by
    rw [hm']
    refine permAt_update_sent fF (permAt_update_sent fF h hs₁) ?_
    rw [Function.update_of_ne (by omega)]
    exact hs₂
  have hT : time CP CM D S.length = T16 CP D S.length * (iterTime CM D S.length + 12) +
      T16 CP D S.length + 60 := rfl
  have hLT : (radicalPerms P16 S).length * (iterTime CM D S.length + 2) ≤
      T16 CP D S.length * (iterTime CM D S.length + 2) := Nat.mul_le_mul_right _ hRPl
  refine ⟨by rw [hT]; nlinarith, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Data.write_mem, Data.write_regs, hI₂.r3_eq, hF]
    change PermListAt w m' R3 _ F
    rw [← map_fst_pairsF O P16 S]
    refine ⟨by rw [List.length_map]; omega, ?_, fun j hj => ?_⟩
    · rw [List.length_map, hm', Function.update_of_ne (by omega), Function.update_self]
    · rw [List.length_map] at hj
      obtain ⟨h₁, -⟩ := hI₂.recs j hj
      rw [hF] at h₁
      rw [List.getElem_map, hm'₁ _ (by omega) (by omega)]
      exact keepP h₁
  · simp only [Data.write_mem, Data.write_regs, hI₂.r2_eq, hF]
    change PermListAt w m' (R3 + 1 + (radicalPerms P16 S).length) _ F
    rw [← map_snd_pairsF O P16 S]
    refine ⟨by rw [List.length_map]; omega, ?_, fun j hj => ?_⟩
    · rw [List.length_map, hm', Function.update_self]
    · rw [List.length_map] at hj
      obtain ⟨-, h₂⟩ := hI₂.recs j hj
      rw [hF] at h₂
      rw [List.getElem_map, show R3 + 1 + (radicalPerms P16 S).length + 1 + j =
        R3 + 1 + (radicalPerms P16 S).length + 1 + j from rfl, hm'₁ _ (by omega) (by omega)]
      exact keepP h₂
  · wram_simp [hI₂.r3_eq]; have := hp₁.f_le; omega
  · wram_simp [hI₂.r2_eq]; have := hp₁.f_le; omega
  · wram_simp [hF]; omega
  · simp only [Data.write_mem]
    change m' c = x.mem c
    have := hp₁.f_le
    rw [hm'₁ c (by omega) (by omega), hI₂.mem_lo c (by omega)]
    exact hp₁.mem_lt c hc
  · wram_simp [hI₂.p3_eq]
  · wram_simp [hI₂.p2_eq]
  · wram_simp [hI₂.n2r_eq]
  · wram_simp [hI₂.beta_eq]
  · wram_simp [hI₂.half_eq]

/-- `RadicalGensW.exec` on renamed registers. -/
theorem exec_rename (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {r' w : ℕ}
    (g : Fin (66 + (CP.r + CM.r)) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {D f : ℕ} {S : List (GL (Fin D) ℤ)} (hf : x.regs (g frontier) = f)
    (hn2 : x.regs (g n2r) = 2 ^ D) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2)
    (hS3 : PermListAt w x.mem (x.regs (g p3)) (S.map permOf3) f)
    (hS2 : PermListAt w x.mem (x.regs (g p2)) (S.map permOf2) f)
    (hfit : Fits w (f + alloc CP CM D S.length)) :
    ∃ y, ExecWithin w ((program CP CM).rename g) x y (time CP CM D S.length) ∧
      PermListAt w y.mem (y.regs (g r3)) ((radicalGens O P16 S).map permOf3)
        (y.regs (g frontier)) ∧
      PermListAt w y.mem (y.regs (g r2)) ((radicalGens O P16 S).map permOf2)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g r3) ∧ f ≤ y.regs (g r2) ∧ y.regs (g frontier) ≤ f + alloc CP CM D S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g p3) = x.regs (g p3) ∧
      y.regs (g p2) = x.regs (g p2) ∧ y.regs (g n2r) = 2 ^ D ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CP CM hw (x.comap g) hf hn2 hbeta hhalf hS3 hS2 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end RadicalGensW

end RadicalRemovalW

end SingleExponentialLIP.WordRAM
