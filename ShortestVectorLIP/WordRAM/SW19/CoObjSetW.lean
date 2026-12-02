import ShortestVectorLIP.WordRAM.SW19.CoObjSet5
import ShortestVectorLIP.WordRAM.SW19.CoObjW4

/-!
# [SW19, Theorem 17] on the word RAM: the set case of CL_Object after its entries (M9, W6)

The program `ObjSetW.code C` of the interface `ObjSetFin O` (`WordRAM/SW19/CoObjW.lean`): from the
request record of `.obj N (.set l) D` and the answers `Λs` of the entries, the outcome record of
`objSetIter N (objSetInstsL (ser O) l Λs) D`, i.e. the first request `.set N x₀ D` of the iterated
instance of CL_Set on the instances `x₀ :: rest` of the classes and the frame of the state
`iterSet N rest`. It runs `ObjSetKeysW C` (the keys `kf j = cform (ser O) Xⱼ Λⱼ` and
`k2 j = ser O Λⱼ`, a chain), `ObjSetRevW` (the arrays of the keys) and `ObjSetTailW` (the array of
the instances), then writes the request, the frame `[5, 3, N, →xs, 1]` and the call record. By
`objSetInstsL_eq_index` the instances are `objSetInstsL (ser O) l Λs`.

This gives `objSetFin C : ObjSetFin O` and the transitions `objTransFull C := objTrans (objSetFin C)`
of CL_Object (procedure `5`). The program depends only on the membership code `C`.

Registers `Fin (6 + (18 + bkS C))`: the six roles of `ObjSetFin`, the registers `6, …, 23` and one
shared bank `24 + j` (`mbank`).

## Main results

* `objSetTime C N t n n'`: the bound, for `t` entries, the tree size `n` of the set and `n'`
  bounding the tree sizes of the answers (as objects) and of the set;
* `ObjSetW.exec`; **`objSetFin C`**, **`objTransFull C`**.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19
open Algorithm.SW19.CLObj

/-! ### Level W: the arrays of the keys -/

/-- **The array of the first words of a reversed chain** is the list of word lists of its
entries. -/
theorem objSet_wordListListAt_rev1 {w : ℕ} {m : ℕ → ℕ} {F F' : ℕ} {vs : List (ℕ × ℕ)}
    {g : ℕ → List ℕ} (hF : F + 1 + vs.length ≤ F') (h0 : m F = vs.length)
    (h1 : ∀ i (hi : i < vs.length), m (F + 1 + i) = (vs[vs.length - 1 - i]'(by omega)).1)
    (hk : ∀ i (hi : i < vs.length), WordListAt w m (vs[vs.length - 1 - i]'(by omega)).1 (g i) F') :
    WordListListAt w m F ((List.range vs.length).map g) F' := by
  refine ⟨by simpa using hF, by simpa using h0, fun i hi => ?_⟩
  have hi' : i < vs.length := by simpa using hi
  rw [h1 i hi']
  simp only [List.getElem_map, List.getElem_range]
  exact hk i hi'

/-- **The array of the second words of a reversed chain** is the list of word lists of its
entries. -/
theorem objSet_wordListListAt_rev2 {w : ℕ} {m : ℕ → ℕ} {F F' : ℕ} {vs : List (ℕ × ℕ)}
    {g : ℕ → List ℕ} (hF : F + 1 + vs.length ≤ F') (h0 : m F = vs.length)
    (h1 : ∀ i (hi : i < vs.length), m (F + 1 + i) = (vs[vs.length - 1 - i]'(by omega)).2)
    (hk : ∀ i (hi : i < vs.length), WordListAt w m (vs[vs.length - 1 - i]'(by omega)).2 (g i) F') :
    WordListListAt w m F ((List.range vs.length).map g) F' := by
  refine ⟨by simpa using hF, by simpa using h0, fun i hi => ?_⟩
  have hi' : i < vs.length := by simpa using hi
  rw [h1 i hi']
  simp only [List.getElem_map, List.getElem_range]
  exact hk i hi'

/-- An entry is at most as large as the set. -/
theorem objSet_objSize_getElem_le {N : ℕ} (l : List (HFObj N)) {j : ℕ} (hj : j < l.length) :
    Keys.objSize l[j] ≤ Keys.objSize (HFObj.set l) := by
  have h : Keys.objSize l[j] ≤ (l.map Keys.objSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))
  have e : Keys.objSize (HFObj.set l) = Keys.objListSize l + 1 := rfl
  rw [e, Keys.objListSize_eq_sum]
  omega

/-- The number of entries is at most the size of the set. -/
theorem objSet_length_le_objSize {N : ℕ} (l : List (HFObj N)) :
    l.length ≤ Keys.objSize (HFObj.set l) := by
  have h := SerW.length_le_sum_objSize l
  have e : Keys.objSize (HFObj.set l) = Keys.objListSize l + 1 := rfl
  rw [e, Keys.objListSize_eq_sum]
  omega

/-- **The instances of the set case by indices** (`objSetInstsL_eq_index` with the keys
`objSetKf`, `objSetK2`). -/
theorem objSetInstsL_eq_keys (O : MembershipOracle) {N : ℕ} (l : List (HFObj N))
    (Λs : List (LCoset N)) (hlen : Λs.length = l.length) :
    objSetInstsL (ser O) l Λs = (ordClasses (objSetKf O l Λs) (List.range l.length)).map
      (objSetInstOf (fun j => Λs.getD j (1, [])) (objSetK2 O Λs)) := by
  rw [objSetInstsL_eq_index (ser O) l Λs hlen (objSetKf O l Λs) (objSetK2 O Λs)
    (fun j hj => by
      unfold objSetKf cform
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj])
    (fun j hj => by
      unfold objSetK2
      rw [List.getD_eq_getElem _ _ (by omega)])]
  rfl

/-- The ordered partition of a nonempty list is nonempty. -/
theorem objSet_ordClasses_length_pos {α : Type} (key : α → List ℕ) {l : List α} {x : α}
    (hx : x ∈ l) : 0 < (ordClasses key l).length := by
  unfold ordClasses
  rw [List.length_map]
  exact List.length_pos_of_mem (mem_keyList.2 ⟨x, hx, rfl⟩)

/-! ### The bound -/

/-- **The bound on the instructions and cells of the set case after the entries**, for the
membership code `C`, the degree `N`, `t` entries, the tree size `n` of the set and a bound `n'`
on the tree sizes of the set and of the answers (as objects): the keys, the arrays of the keys and
the instances (each with its cells), and the records. -/
def objSetTime {O : MembershipOracle} (C : MembershipCode O) (N t n n' : ℕ) : ℕ :=
  ObjSetKeysW.time C N t n n' + t * ObjSetKeysW.bodyAlloc C N n n' + ObjSetRevW.time t +
    ObjSetRevW.alloc t + ObjSetTailW.time N t (SerW.serBound N n') + ObjSetTailW.alloc N t + 100

/-- The bound `n'` of a set `l` with answers `Λs`: the tree size of the set plus the generators of
the answers, plus `2`. -/
def objSetSize' {N : ℕ} (l : List (HFObj N)) (Λs : List (LCoset N)) : ℕ :=
  Keys.objSize (HFObj.set l) + (Λs.map fun Λ => Λ.2.length).sum + 2

/-- The bound of the set case of `l` with answers `Λs`. -/
def objSetTimeOf {O : MembershipOracle} (C : MembershipCode O) {N : ℕ} (l : List (HFObj N))
    (Λs : List (LCoset N)) : ℕ :=
  objSetTime C N l.length (Keys.objSize (HFObj.set l)) (objSetSize' l Λs)

/-! ### The program -/

namespace ObjSetW

variable {O : MembershipOracle}

/-- The registers of the shared bank. -/
abbrev bkS (C : MembershipCode O) : ℕ := 130 + SerTrans.rT C

/-- The shared bank: register `j` of a routine with at most `bkS C` registers is register
`24 + j`. -/
def mbank (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkS C) (j : Fin kk) :
    Fin (6 + (18 + bkS C)) :=
  ⟨24 + j.val, by have := j.2; omega⟩

theorem mbank_injective (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkS C) :
    (mbank C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [mbank] at this; exact Fin.ext (by omega)

theorem mbank_ne (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkS C) (j : Fin kk)
    (r : Fin (6 + (18 + bkS C))) (hr : r.val < 24) : mbank C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [mbank] at this; omega

theorem le_keys (C : MembershipCode O) : 24 + ObjSetKeysW.bkK C ≤ bkS C := by
  unfold bkS ObjSetKeysW.bkK; omega
theorem le_rev (C : MembershipCode O) : 16 ≤ bkS C := by unfold bkS; omega
theorem le_tail (C : MembershipCode O) : 120 ≤ bkS C := by unfold bkS; omega

/-- `ObjSetKeysW C` in the shared bank. -/
abbrev kbM (C : MembershipCode O) : Fin (24 + ObjSetKeysW.bkK C) → Fin (6 + (18 + bkS C)) :=
  mbank C (le_keys C)
/-- `ObjSetRevW` in the shared bank. -/
abbrev rbM (C : MembershipCode O) : Fin 16 → Fin (6 + (18 + bkS C)) := mbank C (le_rev C)
/-- `ObjSetTailW` in the shared bank. -/
abbrev tbM (C : MembershipCode O) : Fin 120 → Fin (6 + (18 + bkS C)) := mbank C (le_tail C)

section Roles

variable {C : MembershipCode O}

/-- Bank register: `ObjSetKeysW.px`. -/
abbrev kPx : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.px
/-- Bank register: `ObjSetKeysW.pa`. -/
abbrev kPa : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.pa
/-- Bank register: `ObjSetKeysW.pn`. -/
abbrev kPn : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.pn
/-- Bank register: `ObjSetKeysW.beta`. -/
abbrev kBeta : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.beta
/-- Bank register: `ObjSetKeysW.half`. -/
abbrev kHalf : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.half
/-- Bank register: `ObjSetKeysW.frontier`. -/
abbrev kFr : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.frontier
/-- Bank register: `ObjSetKeysW.res`. -/
abbrev kRes : Fin (6 + (18 + bkS C)) := kbM C ObjSetKeysW.res
/-- Bank register: `ObjSetRevW.pc`. -/
abbrev vPc : Fin (6 + (18 + bkS C)) := rbM C ObjSetRevW.pc
/-- Bank register: `ObjSetRevW.pn`. -/
abbrev vPn : Fin (6 + (18 + bkS C)) := rbM C ObjSetRevW.pn
/-- Bank register: `ObjSetRevW.frontier`. -/
abbrev vFr : Fin (6 + (18 + bkS C)) := rbM C ObjSetRevW.frontier
/-- Bank register: `ObjSetRevW.res`. -/
abbrev vRes : Fin (6 + (18 + bkS C)) := rbM C ObjSetRevW.res
/-- Bank register: `ObjSetTailW.pa`. -/
abbrev aPa : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.pa
/-- Bank register: `ObjSetTailW.pka`. -/
abbrev aPka : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.pka
/-- Bank register: `ObjSetTailW.pkb`. -/
abbrev aPkb : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.pkb
/-- Bank register: `ObjSetTailW.pn`. -/
abbrev aPn : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.pn
/-- Bank register: `ObjSetTailW.pt`. -/
abbrev aPt : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.pt
/-- Bank register: `ObjSetTailW.frontier`. -/
abbrev aFr : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.frontier
/-- Bank register: `ObjSetTailW.res`. -/
abbrev aRes : Fin (6 + (18 + bkS C)) := tbM C ObjSetTailW.res

/-- The bank registers of `ObjSetKeysW` are distinct. -/
theorem kroles :
    (kPx (C := C)) ≠ kPa ∧ (kPx (C := C)) ≠ kPn ∧ (kPx (C := C)) ≠ kBeta ∧
      (kPx (C := C)) ≠ kHalf ∧ (kPx (C := C)) ≠ kFr ∧ (kPa (C := C)) ≠ kPn ∧
      (kPa (C := C)) ≠ kBeta ∧ (kPa (C := C)) ≠ kHalf ∧ (kPa (C := C)) ≠ kFr ∧
      (kPn (C := C)) ≠ kBeta ∧ (kPn (C := C)) ≠ kHalf ∧ (kPn (C := C)) ≠ kFr ∧
      (kBeta (C := C)) ≠ kHalf ∧ (kBeta (C := C)) ≠ kFr ∧ (kHalf (C := C)) ≠ kFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [mbank] at this

end Roles

/-- The degree `N`. -/
abbrev nn {M : ℕ} : Fin (6 + (18 + M)) := ⟨6, by omega⟩
/-- The set `X`. -/
abbrev px {M : ℕ} : Fin (6 + (18 + M)) := ⟨7, by omega⟩
/-- The allowed coset `Δρ`. -/
abbrev pd {M : ℕ} : Fin (6 + (18 + M)) := ⟨8, by omega⟩
/-- The number `t` of entries. -/
abbrev tt {M : ℕ} : Fin (6 + (18 + M)) := ⟨9, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (6 + (18 + M)) := ⟨10, by omega⟩
/-- The chain of the keys. -/
abbrev ch {M : ℕ} : Fin (6 + (18 + M)) := ⟨11, by omega⟩
/-- The array of the keys `kf`. -/
abbrev ka {M : ℕ} : Fin (6 + (18 + M)) := ⟨12, by omega⟩
/-- The array of the keys `k2`. -/
abbrev kb {M : ℕ} : Fin (6 + (18 + M)) := ⟨13, by omega⟩
/-- The array of the instances. -/
abbrev ia {M : ℕ} : Fin (6 + (18 + M)) := ⟨14, by omega⟩
/-- The first instance. -/
abbrev i0 {M : ℕ} : Fin (6 + (18 + M)) := ⟨15, by omega⟩
/-- The request record. -/
abbrev rq {M : ℕ} : Fin (6 + (18 + M)) := ⟨16, by omega⟩
/-- The frame. -/
abbrev fr {M : ℕ} : Fin (6 + (18 + M)) := ⟨17, by omega⟩
/-- Address scratch. -/
abbrev tmp {M : ℕ} : Fin (6 + (18 + M)) := ⟨18, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (6 + (18 + M)) := ⟨19, by omega⟩
/-- Constant three. -/
abbrev three {M : ℕ} : Fin (6 + (18 + M)) := ⟨20, by omega⟩
/-- Constant four. -/
abbrev four {M : ℕ} : Fin (6 + (18 + M)) := ⟨21, by omega⟩
/-- Constant five. -/
abbrev five {M : ℕ} : Fin (6 + (18 + M)) := ⟨22, by omega⟩

variable (C : MembershipCode O)

/-- `ObjSetKeysW C` in the bank. -/
def keysCode : Code .standard (6 + (18 + bkS C)) := (ObjSetKeysW.program C).rename (kbM C)
/-- `ObjSetRevW` in the bank. -/
def revCode : Code .standard (6 + (18 + bkS C)) := ObjSetRevW.program.rename (rbM C)
/-- `ObjSetTailW` in the bank. -/
def tailCode : Code .standard (6 + (18 + bkS C)) := ObjSetTailW.program.rename (tbM C)

/-- **The set case of CL_Object after its entries.** -/
def code : Code .standard (6 + (18 + bkS C)) := ram[
  one ← #1; zero ← #0; three ← #3; four ← #4; five ← #5;
  tmp ← sfQ + one; nn ← *tmp; tmp ← tmp + one; px ← *tmp; tmp ← tmp + one; pd ← *tmp;
  tmp ← px + one; tt ← *tmp;
  kPx ← px; kPa ← sfArr; kPn ← tt; kBeta ← sfBeta; kHalf ← sfHalf; kFr ← sfFr; ⟪keysCode C⟫;
  ch ← kRes; sfFr ← kFr;
  vPc ← ch; vPn ← tt; vFr ← sfFr; ⟪revCode C⟫; ka ← vRes; sfFr ← vFr;
  kb ← ka + one; kb ← kb + tt;
  aPa ← sfArr; aPka ← ka; aPkb ← kb; aPn ← nn; aPt ← tt; aFr ← sfFr; ⟪tailCode C⟫;
  ia ← aRes; sfFr ← aFr;
  tmp ← ia + one; i0 ← *tmp;
  rq ← sfFr; *rq ← four; tmp ← rq + one; *tmp ← nn; tmp ← tmp + one; *tmp ← i0;
  tmp ← tmp + one; *tmp ← pd;
  fr ← tmp + one; *fr ← five; tmp ← fr + one; *tmp ← three; tmp ← tmp + one; *tmp ← nn;
  tmp ← tmp + one; *tmp ← ia; tmp ← tmp + one; *tmp ← one;
  sfRes ← tmp + one; *sfRes ← zero; tmp ← sfRes + one; *tmp ← rq; tmp ← tmp + one; *tmp ← fr;
  sfFr ← tmp + one ]

set_option maxHeartbeats 32000000 in
/-- **The set case of CL_Object after its entries on the word RAM** (the contract of
`ObjSetFin`, with the bound `objSetTimeOf C l Λs`). -/
theorem exec {w : ℕ} (x : Data (6 + (18 + bkS C))) {N f : ℕ} {l : List (HFObj N)}
    {Λs : List (LCoset N)} {D : LCoset N} (hw : 2 ≤ w) (hbeta : x.regs sfBeta = radix w)
    (hhalf : x.regs sfHalf = w / 2) (hf : x.regs sfFr = f)
    (hreq : CoReqAt w x.mem (x.regs sfQ) (.obj N (.set l) D) f)
    (hA : LCosetListAt w x.mem (x.regs sfArr) Λs f) (hlen : Λs.length = l.length)
    (hpos : 0 < l.length) (hfit : Fits w (f + objSetTimeOf C l Λs)) :
    ∃ y, ExecWithin w (code C) x y (objSetTimeOf C l Λs) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs sfRes)
        (objSetIter N (objSetInstsL (ser O) l Λs) D) (y.regs sfFr) ∧
      f ≤ y.regs sfFr ∧ y.regs sfFr ≤ f + objSetTimeOf C l Λs ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs sfBeta = x.regs sfBeta ∧ y.regs sfHalf = x.regs sfHalf := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs sfQ = v := ⟨_, rfl⟩
  obtain ⟨A, hA'⟩ : ∃ v, x.regs sfArr = v := ⟨_, rfl⟩
  rw [hQ] at hreq
  rw [hA'] at hA
  obtain ⟨hQf, -, hQN, hQX, hQD⟩ := hreq
  obtain ⟨PX, hPX⟩ : ∃ v, x.mem (Q + 2) = v := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ v, x.mem (Q + 3) = v := ⟨_, rfl⟩
  have hX : HFObjAt w x.mem PX (.set l) f := by rw [← hPX]; exact hQX
  have hD : LCosetAt w x.mem PD D f := by rw [← hPD]; exact hQD
  have hN : x.mem (Q + 1) = N := hQN
  obtain ⟨hPXf, hPXt⟩ : PX + 1 + l.length < f ∧ x.mem (PX + 1) = l.length := by
    cases hX with
    | set _ hp _ hl _ => exact ⟨hp, hl⟩
  have hPDf : PD + 2 < f := hD.1
  have hAf : A + 1 + Λs.length ≤ f := hA.1
  -- the sizes
  set t := l.length with htdef
  set n := Keys.objSize (HFObj.set l) with hndef
  set n' := objSetSize' l Λs with hn'def
  set ℓ := SerW.serBound N n' with hℓdef
  have hnn' : n ≤ n' := by rw [hn'def]; unfold objSetSize'; omega
  have hsz : ∀ j (hj : j < l.length), Keys.objSize l[j] ≤ n :=
    fun j hj => objSet_objSize_getElem_le l hj
  have hsz' : ∀ Λ ∈ Λs, Λ.2.length + 2 ≤ n' := by
    intro Λ hΛ
    have : Λ.2.length ≤ (Λs.map fun Λ => Λ.2.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun Λ : LCoset N => Λ.2.length) hΛ)
    rw [hn'def]; unfold objSetSize'; omega
  have hℓ : ∀ j < t, (objSetKf O l Λs j).length ≤ ℓ ∧ (objSetK2 O Λs j).length ≤ ℓ := by
    intro j hj
    have hj' : j < Λs.length := by omega
    constructor
    · unfold objSetKf
      refine (length_ser_le O _).trans (Nat.mul_le_mul_left _ ?_)
      rw [Keys.objSize_relabelObj, List.getD_eq_getElem _ _ hj]
      exact (hsz j hj).trans hnn'
    · unfold objSetK2
      refine (length_ser_le O _).trans (Nat.mul_le_mul_left _ ?_)
      rw [List.getD_eq_getElem _ _ hj']
      exact hsz' _ (List.getElem_mem hj')
  obtain ⟨I₀, rest, hcons⟩ : ∃ a r, (ordClasses (objSetKf O l Λs) (List.range t)).map
      (objSetInstOf (fun j => Λs.getD j (1, [])) (objSetK2 O Λs)) = a :: r :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by
      rw [List.length_map]; exact objSet_ordClasses_length_pos _ (List.mem_range.2 hpos)))
  rw [objSetInstsL_eq_keys O l Λs hlen, hcons]
  set Ab := ObjSetKeysW.bodyAlloc C N n n' with hAb
  have htime : objSetTimeOf C l Λs = ObjSetKeysW.time C N t n n' + t * Ab +
      ObjSetRevW.time t + ObjSetRevW.alloc t + ObjSetTailW.time N t ℓ +
      ObjSetTailW.alloc N t + 100 := rfl
  have hral : ObjSetRevW.alloc t = 2 * t + 2 := rfl
  rw [htime] at hfit ⊢
  have f1 : Fits w 1 := (objSet_fits_two hw).of_le (by omega)
  have f5 : Fits w 5 := hfit.of_le (by omega)
  have fQ : Fits w (Q + 1 + 1 + 1) := hfit.of_le (by omega)
  have fQ1 : Fits w (Q + 1) := hfit.of_le (by omega)
  have fQ2 : Fits w (Q + 1 + 1) := hfit.of_le (by omega)
  have fPX : Fits w (PX + 1) := hfit.of_le (by omega)
  obtain ⟨kr1, kr2, kr3, kr4, kr5, kr6, kr7, kr8, kr9, kr10, kr11, kr12, kr13, kr14, kr15⟩ :=
    kroles (C := C)
  unfold code
  wram_exec [hQ, hN, hPX, hPD, hPXt, hA', hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁px : x₁.regs kPx = PX := by subst hx₁; wram_simp [hQ, hPX]
  have x₁pa : x₁.regs kPa = A := by subst hx₁; wram_simp [hA']
  have x₁pn : x₁.regs kPn = t := by subst hx₁; wram_simp [hQ, hPX, hPXt]
  have x₁beta : x₁.regs kBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs kHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁fr : x₁.regs kFr = f := by subst hx₁; wram_simp [hf]
  have x₁nn : x₁.regs nn = N := by subst hx₁; wram_simp [hQ, hN]
  have x₁pd : x₁.regs pd = PD := by subst hx₁; wram_simp [hQ, hPD]
  have x₁tt : x₁.regs tt = t := by subst hx₁; wram_simp [hQ, hPX, hPXt]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have x₁four : x₁.regs four = 4 := by subst hx₁; wram_simp
  have x₁five : x₁.regs five = 5 := by subst hx₁; wram_simp
  have x₁arr : x₁.regs sfArr = A := by subst hx₁; wram_simp [hA']
  have x₁b : x₁.regs sfBeta = x.regs sfBeta := by subst hx₁; wram_simp
  have x₁h : x₁.regs sfHalf = x.regs sfHalf := by subst hx₁; wram_simp
  -- the keys
  wram_call (ObjSetKeysW.exec C hw (x₁.comap (kbM C)) (N := N) (f := f) (n := n) (n' := n')
    (l := l) (Λs := Λs) x₁fr
    (by show HFObjAt w x₁.mem (x₁.regs kPx) (.set l) f
        rw [x₁px, em₁]; exact hX)
    (by show LCosetListAt w x₁.mem (x₁.regs kPa) Λs f
        rw [x₁pa, em₁]; exact hA)
    hlen x₁pn x₁beta x₁half hsz hsz' (hfit.of_le (show f + t * Ab ≤ _ by omega)))
    renamed (mbank_injective C _) with y₁ ⟨⟨hlo₁, hhi₁, hmem₁, vs, hvsl, hch₁, hkeys₁⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (6 + (18 + bkS C)), r.val < 24 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun i => mbank_ne C _ i r hr
  obtain ⟨CH, hCH⟩ : ∃ v, y₁.regs kRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs kFr = v := ⟨_, rfl⟩
  rw [hCH, hF₁] at hch₁
  rw [hF₁] at hkeys₁ hlo₁ hhi₁
  replace hhi₁ : F₁ ≤ f + t * Ab := hhi₁
  have y₁low : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁tt : y₁.regs tt = t := by rw [k₁ tt (by simp), x₁tt]
  -- the arrays of the keys
  wram_exec [hCH, hF₁, y₁tt]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂pc : x₂.regs vPc = CH := by subst hx₂; wram_simp [hCH]
  have x₂pn : x₂.regs vPn = t := by subst hx₂; wram_simp [y₁tt]
  have x₂fr : x₂.regs vFr = F₁ := by subst hx₂; wram_simp [hF₁]
  have x₂k : ∀ r : Fin (6 + (18 + bkS C)), r.val < 24 → r ≠ ch → r ≠ sfFr →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ vPc := (mbank_ne C _ _ r hr).symm
    have n₂ : r ≠ vPn := (mbank_ne C _ _ r hr).symm
    have n₃ : r ≠ vFr := (mbank_ne C _ _ r hr).symm
    subst hx₂; wram_simp
  wram_call (ObjSetRevW.exec (x₂.comap (rbM C)) (vs := vs) (f := F₁) x₂fr
    (x₂pn.trans hvsl.symm)
    (by show ObjSetChainAt x₂.mem (x₂.regs vPc) vs F₁
        rw [x₂pc, em₂]; exact hch₁)
    (hfit.of_le (by unfold ObjSetRevW.alloc; omega)))
    renamed (mbank_injective C _) with
      y₂ ⟨⟨hres₂, hfr₂, hm₂, hent₂, hm₂', hent₂', hlow₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin (6 + (18 + bkS C)), r.val < 24 → r ≠ ch → r ≠ sfFr →
      y₂.regs r = x₁.regs r := fun r hr h₁ h₂ => by
    rw [hframe₂ r fun i => mbank_ne C _ i r hr, x₂k r hr h₁ h₂, k₁ r hr]
  have hral' : ObjSetRevW.alloc vs.length = 2 * t + 2 := by unfold ObjSetRevW.alloc; omega
  rw [hral'] at hfr₂
  have y₂low : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hlow₂ a ha, em₂]
  have hKA : WordListListAt w y₂.mem F₁ ((List.range t).map (objSetKf O l Λs))
      (F₁ + (2 * t + 2)) := by
    have h := objSet_wordListListAt_rev1 (w := w) (m := y₂.mem) (F' := F₁ + (2 * t + 2))
      (vs := vs) (g := objSetKf O l Λs) (by omega) hm₂ hent₂
      (fun i hi => ((hkeys₁ i hi).1.mono_mem y₂low).mono (by omega))
    rwa [hvsl] at h
  have hKB : WordListListAt w y₂.mem (F₁ + 1 + t) ((List.range t).map (objSetK2 O Λs))
      (F₁ + (2 * t + 2)) := by
    have h := objSet_wordListListAt_rev2 (w := w) (m := y₂.mem) (F := F₁ + 1 + vs.length)
      (F' := F₁ + (2 * t + 2)) (vs := vs) (g := objSetK2 O Λs) (by omega) hm₂' hent₂'
      (fun i hi => ((hkeys₁ i hi).2.mono_mem y₂low).mono (by omega))
    rwa [hvsl] at h
  have y₂tt : y₂.regs tt = t := by rw [k₂ tt (by simp) (by simp) (by simp), x₁tt]
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by simp) (by simp) (by simp), x₁nn]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp) (by simp) (by simp), x₁one]
  have y₂arr : y₂.regs sfArr = A := by rw [k₂ sfArr (by simp) (by simp) (by simp), x₁arr]
  -- the instances
  wram_exec [hres₂, hfr₂, y₂tt, y₂nn, y₂one, y₂arr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃pa : x₃.regs aPa = A := by subst hx₃; wram_simp [y₂arr]
  have x₃pka : x₃.regs aPka = F₁ := by subst hx₃; wram_simp [hres₂]
  have x₃pkb : x₃.regs aPkb = F₁ + 1 + t := by subst hx₃; wram_simp [hres₂, y₂one, y₂tt]
  have x₃pn : x₃.regs aPn = N := by subst hx₃; wram_simp [y₂nn]
  have x₃pt : x₃.regs aPt = t := by subst hx₃; wram_simp [y₂tt]
  have x₃fr : x₃.regs aFr = F₁ + (2 * t + 2) := by subst hx₃; wram_simp [hfr₂]
  have x₃k : ∀ r : Fin (6 + (18 + bkS C)), r.val < 24 → r ≠ ch → r ≠ sfFr → r ≠ ka →
      r ≠ kb → x₃.regs r = x₁.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ aPa := (mbank_ne C _ _ r hr).symm
    have n₂ : r ≠ aPka := (mbank_ne C _ _ r hr).symm
    have n₃ : r ≠ aPkb := (mbank_ne C _ _ r hr).symm
    have n₄ : r ≠ aPn := (mbank_ne C _ _ r hr).symm
    have n₅ : r ≠ aPt := (mbank_ne C _ _ r hr).symm
    have n₆ : r ≠ aFr := (mbank_ne C _ _ r hr).symm
    rw [← k₂ r hr h₁ h₂]
    subst hx₃; wram_simp
  have y₂low₀ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [y₂low a (by omega), y₁low a ha]
  wram_call (ObjSetTailW.exec hw (x₃.comap (tbM C)) (N := N) (t := t) (f := F₁ + (2 * t + 2))
    (ℓ := ℓ) (Λs := Λs) (kf := objSetKf O l Λs) (k2 := objSetK2 O Λs) x₃fr x₃pn x₃pt
    (by show LCosetListAt w x₃.mem (x₃.regs aPa) Λs _
        rw [x₃pa, em₃]; exact (hA.mono_mem y₂low₀).mono (by omega))
    hlen
    (by show WordListListAt w x₃.mem (x₃.regs aPka) _ _
        rw [x₃pka, em₃]; exact hKA)
    (by show WordListListAt w x₃.mem (x₃.regs aPkb) _ _
        rw [x₃pkb, em₃]; exact hKB)
    hℓ (hfit.of_le (by omega)))
    renamed (mbank_injective C _) with y₃ ⟨⟨hlo₃, hhi₃, hlow₃, hIA₃⟩, hframe₃⟩
  have k₃ : ∀ r : Fin (6 + (18 + bkS C)), r.val < 24 → r ≠ ch → r ≠ sfFr → r ≠ ka →
      r ≠ kb → y₃.regs r = x₁.regs r := fun r hr h₁ h₂ h₃ h₄ => by
    rw [hframe₃ r fun i => mbank_ne C _ i r hr, x₃k r hr h₁ h₂ h₃ h₄]
  obtain ⟨IA, hIA⟩ : ∃ v, y₃.regs aRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs aFr = v := ⟨_, rfl⟩
  rw [hIA, hF₃, hcons] at hIA₃
  rw [hF₃] at hlo₃ hhi₃
  have y₃low : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hlow₃ a (by omega), em₃, y₂low₀ a ha]
  obtain ⟨I0, hI0⟩ : ∃ v, y₃.mem (IA + 1) = v := ⟨_, rfl⟩
  have hI0' : SetInstAt w y₃.mem I0 I₀ F₃ := by
    have := hIA₃.2.2 0 (by simp)
    rwa [Nat.add_zero, hI0] at this
  have hIAF : IA + 1 + (I₀ :: rest).length ≤ F₃ := hIA₃.1
  have y₃nn : y₃.regs nn = N := by
    rw [k₃ nn (by simp) (by simp) (by simp) (by simp) (by simp), x₁nn]
  have y₃pd : y₃.regs pd = PD := by
    rw [k₃ pd (by simp) (by simp) (by simp) (by simp) (by simp), x₁pd]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by simp) (by simp) (by simp) (by simp) (by simp), x₁one]
  have y₃zero : y₃.regs zero = 0 := by
    rw [k₃ zero (by simp) (by simp) (by simp) (by simp) (by simp), x₁zero]
  have y₃three : y₃.regs three = 3 := by
    rw [k₃ three (by simp) (by simp) (by simp) (by simp) (by simp), x₁three]
  have y₃four : y₃.regs four = 4 := by
    rw [k₃ four (by simp) (by simp) (by simp) (by simp) (by simp), x₁four]
  have y₃five : y₃.regs five = 5 := by
    rw [k₃ five (by simp) (by simp) (by simp) (by simp) (by simp), x₁five]
  have y₃b : y₃.regs sfBeta = x.regs sfBeta := by
    rw [k₃ sfBeta (by simp) (by simp) (by simp) (by simp) (by simp), x₁b]
  have y₃h : y₃.regs sfHalf = x.regs sfHalf := by
    rw [k₃ sfHalf (by simp) (by simp) (by simp) (by simp) (by simp), x₁h]
  have hrevt : ObjSetRevW.time vs.length = ObjSetRevW.time t := by rw [hvsl]
  have fE : ∀ i ≤ 13, Fits w (F₃ + i) := fun i hi => hfit.of_le (by omega)
  have fIA : Fits w (IA + 1) := hfit.of_le (by omega)
  have g₁ : Fits w (F₃ + 1) := fE 1 (by omega)
  have g₂ : Fits w (F₃ + 1 + 1) := fE 2 (by omega)
  have g₃ : Fits w (F₃ + 1 + 1 + 1) := fE 3 (by omega)
  have g₄ : Fits w (F₃ + 1 + 1 + 1 + 1) := fE 4 (by omega)
  have g₅ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1) := fE 5 (by omega)
  have g₆ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1) := fE 6 (by omega)
  have g₇ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 7 (by omega)
  have g₈ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 8 (by omega)
  have g₉ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 9 (by omega)
  have g₁₀ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 10 (by omega)
  have g₁₁ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 11 (by omega)
  have g₁₂ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 12 (by omega)
  have hkt : ObjSetKeysW.time C N l.length n n' = ObjSetKeysW.time C N t n n' := rfl
  wram_exec [hIA, hF₃, hI0, y₃nn, y₃pd, y₃one, y₃zero, y₃three, y₃four, y₃five]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact y₃low c hc,
    by wram_simp; exact y₃b, by wram_simp; exact y₃h⟩
  show GYieldAt coRep (objStateRep O) w _ _ (.call (.set N I₀ D) (.iterSet N rest)) _
  refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
  · show CoReqAt w _ _ (.set N I₀ D) _
    refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
    · show CoReqField w _ _ (.set N I₀ D) _
      wram_simp
      exact ((show CoReqField w y₃.mem I0 (.set N I₀ D) F₃ from hI0').mono_mem
        fun c hc => by sw19co_upd).mono (by omega)
    · show LCosetAt w _ _ D _
      wram_simp
      exact (hD.mono_mem fun c hc => by sw19co_upd; exact y₃low c hc).mono (by omega)
  · show ObjStateAt w _ _ (.iterSet N rest) _
    refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, I₀ :: rest, ?_, ?_, ?_⟩
    · wram_simp
      exact (hIA₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      simp
    · wram_simp
      rfl

end ObjSetW

/-! ### The set-final program and the transitions of CL_Object -/

/-- **The set case of CL_Object after its entries** (`ObjSetFin O`) for the membership code `C`
of `O`: the program `ObjSetW.code C` with the bound `objSetTimeOf C l Λs`. -/
def objSetFin {O : MembershipOracle} (C : MembershipCode O) : ObjSetFin O where
  rk := 18 + ObjSetW.bkS C
  code := ObjSetW.code C
  time := fun l Λs _ => objSetTimeOf C l Λs
  exec := fun {_} x {_} {_} {_} {_} {_} hw hbeta hhalf hf hreq hA hlen hpos hfit =>
    ObjSetW.exec C x hw hbeta hhalf hf hreq hA hlen hpos hfit

/-- The bound of `objSetFin C`. -/
theorem objSetFin_time {O : MembershipOracle} (C : MembershipCode O) {N : ℕ}
    (l : List (HFObj N)) (Λs : List (LCoset N)) (D : LCoset N) :
    (objSetFin C).time l Λs D = objSetTimeOf C l Λs :=
  rfl

/-- **The transitions of CL_Object** (procedure `5`) for the membership code `C`, with the
set-final program `objSetFin C`. -/
def objTransFull {O : MembershipOracle} (C : MembershipCode O) : ProcTrans 5 (objCo O) :=
  objTrans (objSetFin C)

/-- **One fixed program**: the code of the transitions depends only on the membership code. -/
theorem objTransFull_codes {O : MembershipOracle} (C : MembershipCode O) :
    (objTransFull C).startCode = ObjStartW.startCode ∧
      (objTransFull C).resumeCode = ObjResumeW.code (objSetFin C) :=
  ⟨rfl, rfl⟩

end ShortestVectorLIP.WordRAM.SW19W
