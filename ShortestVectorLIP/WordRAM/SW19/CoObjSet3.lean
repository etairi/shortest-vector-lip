import ShortestVectorLIP.WordRAM.SW19.CoObjSet2

/-!
# [SW19, Theorem 17] on the word RAM: the instances of the classes (M9, W6)

The loop over the classes of the set case of CL_Object after its entries (`ObjSetFin`). For each
class `I` (a list of indices of entries, stored as the list of the pairs `e j = (→Λⱼ, →kⱼ)`, a
pointer to the answer `Λⱼ` and one to its key `kⱼ = ser Λⱼ`), the program `ObjSetClassW` builds the
instance of CL_Set `objSetInstOf Λ k I`: the list of the keys of `I` (`ObjSetCopyW`), the ordered
partition of `I` by these keys (`OrdClassesW`), the last pair of each block (`ObjSetLastW`), as the
list `[(Λᵢ, Λᵢ)]` of the last indices `i` of the blocks, with the parameters `A = univ`, `C = ∅`.
The instances form a chain at the frontier, most recent first. It proves no numbered statement of
[SW19] or of the paper.

Registers `Fin 100`: the bank `0, …, 79` (`OrdClassesW`, `ObjSetCopyW`, `ObjSetLastW`), the inputs
and constants `80, …, 86` (kept), the scratch registers from `87`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

/-! ### Level F -/

/-- **The instance of CL_Set of a class** `I` of indices: for each block of the ordered partition
of `I` by `k`, the pair `(Λᵢ, Λᵢ)` of its last index `i`; the parameters `univ` and `∅`. -/
def objSetInstOf {N : ℕ} (Λ : ℕ → LCoset N) (k : ℕ → List ℕ) (I : List ℕ) : SetInst N :=
  ⟨((ordClasses k I).map fun I' => Λ (I'.getLastD 0)).map fun c => (c, c), Finset.univ, ∅⟩

/-- The first word of the last pair of a mapped nonempty list. -/
theorem objSet_lastFst_map (e : ℕ → ℕ × ℕ) {c : List ℕ} (hc : c ≠ []) :
    ObjSetLastW.lastFst (c.map e) = (e (c.getLastD 0)).1 := by
  unfold ObjSetLastW.lastFst
  have hc' : c.map e ≠ [] := by simpa using hc
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hc', Option.getD_some,
    List.getLast_map, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hc,
    Option.getD_some]

/-- The last index of a nonempty list is a member. -/
theorem objSet_getLastD_mem {c : List ℕ} (hc : c ≠ []) : c.getLastD 0 ∈ c := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hc, Option.getD_some]
  exact List.getLast_mem hc

/-- The entry after a new head, at the reversed index. -/
theorem objSet_getElem_cons_sub {α : Type} (a : α) (vs : List α) {i : ℕ}
    (hi : i < vs.length) :
    ((a :: vs)[(a :: vs).length - 1 - i]'(by simp only [List.length_cons]; omega)) = vs[vs.length - 1 - i]'(by omega) := by
  rw [List.getElem_cons, dite_eq_right (by simp; omega)]
  congr 1
  simp only [List.length_cons]
  omega

/-- The new head, at the reversed index of the newest entry. -/
theorem objSet_getElem_cons_last {α : Type} (a : α) (vs : List α) :
    ((a :: vs)[(a :: vs).length - 1 - vs.length]'(by simp)) = a := by
  rw [List.getElem_cons, dite_eq_left (by simp)]

/-- **The list of a class instance** from the array of the last pairs: the cells `SL + 1 + 2i`,
`SL + 2 + 2i` both hold the first word of the last pair of block `i`, a pointer to the answer of
the last index of the block. -/
theorem objSet_setListAt_last {w N : ℕ} {m : ℕ → ℕ} {SL F : ℕ} {e : ℕ → ℕ × ℕ}
    {Λ : ℕ → LCoset N} {k : ℕ → List ℕ} {I : List ℕ}
    (hI : ∀ j ∈ I, LCosetAt w m (e j).1 (Λ j) F)
    (hSL : SL + 1 + 2 * (ordClasses k I).length ≤ F) (h0 : m SL = (ordClasses k I).length)
    (h1 : ∀ i (hi : i < (ordClasses k I).length),
      m (SL + 1 + 2 * i) = ObjSetLastW.lastFst (((ordClasses k I).map (List.map e))[i]'(by simpa))
        ∧ m (SL + 2 + 2 * i) =
          ObjSetLastW.lastFst (((ordClasses k I).map (List.map e))[i]'(by simpa))) :
    SetListAt w m SL (((ordClasses k I).map fun I' => Λ (I'.getLastD 0)).map fun c => (c, c))
      F := by
  refine ⟨by simpa using hSL, by simpa using h0, fun i hi => ?_⟩
  have hi' : i < (ordClasses k I).length := by simpa using hi
  have hne := objSet_ne_nil_of_mem_ordClasses (List.getElem_mem hi')
  have hmem : ((ordClasses k I)[i]).getLastD 0 ∈ I :=
    mem_of_mem_ordClasses (List.getElem_mem hi') (objSet_getLastD_mem hne)
  have e1 := (h1 i hi').1
  have e2 := (h1 i hi').2
  rw [List.getElem_map, objSet_lastFst_map e hne] at e1 e2
  simp only [List.getElem_map]
  exact ⟨by rw [e1]; exact hI _ hmem, by rw [e2]; exact hI _ hmem⟩

/-! ### `ObjSetClassW` -/

namespace ObjSetClassW

/-- The bank of `OrdClassesW`. -/
abbrev ob : Fin 80 → Fin 100 := natBank (k := 80) (n := 100) (by norm_num)
/-- The bank of `ObjSetCopyW`. -/
abbrev cb : Fin 12 → Fin 100 := natBank (k := 12) (n := 100) (by norm_num)
/-- The bank of `ObjSetLastW`. -/
abbrev lb : Fin 16 → Fin 100 := natBank (k := 16) (n := 100) (by norm_num)

/-- Bank register: `OrdClassesW.pe`. -/
abbrev oPe : Fin 100 := ob CoSet.OrdClassesW.pe
/-- Bank register: `OrdClassesW.pk`. -/
abbrev oPk : Fin 100 := ob CoSet.OrdClassesW.pk
/-- Bank register: `OrdClassesW.frontier`. -/
abbrev oFr : Fin 100 := ob CoSet.OrdClassesW.frontier
/-- Bank register: `OrdClassesW.res`. -/
abbrev oRes : Fin 100 := ob CoSet.OrdClassesW.res
/-- Bank register: `ObjSetCopyW.pn`. -/
abbrev cPn : Fin 100 := cb ObjSetCopyW.pn
/-- Bank register: `ObjSetCopyW.ps`. -/
abbrev cPs : Fin 100 := cb ObjSetCopyW.ps
/-- Bank register: `ObjSetCopyW.pds`. -/
abbrev cPds : Fin 100 := cb ObjSetCopyW.pds
/-- Bank register: `ObjSetCopyW.pd`. -/
abbrev cPd : Fin 100 := cb ObjSetCopyW.pd
/-- Bank register: `ObjSetCopyW.pdd`. -/
abbrev cPdd : Fin 100 := cb ObjSetCopyW.pdd
/-- Bank register: `ObjSetLastW.psc`. -/
abbrev lPsc : Fin 100 := lb ObjSetLastW.psc
/-- Bank register: `ObjSetLastW.frontier`. -/
abbrev lFr : Fin 100 := lb ObjSetLastW.frontier
/-- Bank register: `ObjSetLastW.res`. -/
abbrev lRes : Fin 100 := lb ObjSetLastW.res

/-- Input: the classes (`PairListListAt`; kept). -/
abbrev pcl : Fin 100 := 80
/-- Input: the set `univ` (`VSetAt`; kept). -/
abbrev pvu : Fin 100 := 81
/-- Input: the set `∅` (`VSetAt`; kept). -/
abbrev pve : Fin 100 := 82
/-- Constant one. -/
abbrev one : Fin 100 := 83
/-- Constant two. -/
abbrev two : Fin 100 := 84
/-- Constant zero. -/
abbrev zero : Fin 100 := 85
/-- The number of classes. -/
abbrev nc : Fin 100 := 86
/-- The frontier. -/
abbrev frontier : Fin 100 := 87
/-- Output: the chain of the instances. -/
abbrev res : Fin 100 := 88
/-- The loop counter (the class). -/
abbrev c : Fin 100 := 89
/-- The class, a list of pairs. -/
abbrev bB : Fin 100 := 90
/-- Its length. -/
abbrev nB : Fin 100 := 91
/-- The keys of the class. -/
abbrev kb : Fin 100 := 92
/-- The blocks of the class. -/
abbrev sc : Fin 100 := 93
/-- The list of the instance. -/
abbrev sl : Fin 100 := 94
/-- The instance record. -/
abbrev rec : Fin 100 := 95
/-- Address scratch. -/
abbrev t : Fin 100 := 96
/-- Address scratch. -/
abbrev t2 : Fin 100 := 97

/-- `ObjSetCopyW` in the bank. -/
def copyCode : Code .standard 100 := ObjSetCopyW.program.rename cb
/-- `OrdClassesW` in the bank. -/
def ordCode : Code .standard 100 := CoSet.OrdClassesW.program.rename ob
/-- `ObjSetLastW` in the bank. -/
def lastCode : Code .standard 100 := ObjSetLastW.program.rename lb

/-- The instance of class `c`: its keys, its blocks, their last pairs, the instance record and
the chain record. -/
def body : Code .standard 100 := ram[
  t ← pcl + one; t ← t + c; bB ← *t; nB ← *bB;
  kb ← frontier; *kb ← nB;
  cPn ← nB; t ← bB + two; cPs ← t; cPds ← two; t ← kb + one; cPd ← t; cPdd ← one; ⟪copyCode⟫;
  t ← kb + one; t ← t + nB; frontier ← t;
  oPe ← bB; oPk ← kb; oFr ← frontier; ⟪ordCode⟫; sc ← oRes; frontier ← oFr;
  lPsc ← sc; lFr ← frontier; ⟪lastCode⟫; sl ← lRes; frontier ← lFr;
  rec ← frontier; *rec ← sl; t ← rec + one; *t ← pvu; t ← t + one; *t ← pve;
  t ← t + one; *t ← rec; t2 ← t + one; *t2 ← zero; t2 ← t2 + one; *t2 ← res; res ← t;
  frontier ← t2 + one; c ← c + one ]

/-- All classes. -/
def loop : Code .standard 100 := .loop (.lt c nc) body

/-- **The instances of the classes.** -/
def program : Code .standard 100 := ram[
  one ← #1; two ← #2; zero ← #0; nc ← *pcl; res ← #0; c ← #0; ⟪loop⟫ ]

/-- The instruction bound of one class, for classes of at most `T` indices and keys of at most
`ℓ` words. -/
def bodyTime (T ℓ : ℕ) : ℕ :=
  ObjSetCopyW.time T + CoSet.OrdClassesW.time T ℓ + ObjSetLastW.time T + 48

/-- The cells written for one class of at most `T` indices. -/
def bodyAlloc (T : ℕ) : ℕ := T + 1 + CoSet.OrdClassesW.alloc T + ObjSetLastW.alloc T + 6

/-- The instruction bound for `n` classes. -/
def time (n T ℓ : ℕ) : ℕ := n * (bodyTime T ℓ + 2) + 10

theorem bodyTime_mono {T T' ℓ ℓ' : ℕ} (hT : T ≤ T') (hℓ : ℓ ≤ ℓ') :
    bodyTime T ℓ ≤ bodyTime T' ℓ' := by
  unfold bodyTime
  have := ObjSetCopyW.time_mono hT
  have := CoSet.OrdClassesW.time_mono hT hℓ
  have := ObjSetLastW.time_mono hT
  omega

theorem bodyAlloc_mono {T T' : ℕ} (hT : T ≤ T') : bodyAlloc T ≤ bodyAlloc T' := by
  unfold bodyAlloc
  have := CoSet.OrdClassesW.alloc_mono hT
  have := ObjSetLastW.alloc_mono hT
  omega

theorem time_mono {n n' T T' ℓ ℓ' : ℕ} (hn : n ≤ n') (hT : T ≤ T') (hℓ : ℓ ≤ ℓ') :
    time n T ℓ ≤ time n' T' ℓ' := by
  unfold time
  have := bodyTime_mono hT hℓ
  have : n * (bodyTime T ℓ + 2) ≤ n' * (bodyTime T' ℓ' + 2) := Nat.mul_le_mul hn (by omega)
  omega

private theorem reg_ne_o {q : Fin 100} (hq : 80 ≤ q.val) (k : Fin 80) : ob k ≠ q :=
  natBank_ne _ hq k

private theorem reg_ne_c {q : Fin 100} (hq : 80 ≤ q.val) (k : Fin 12) : cb k ≠ q :=
  natBank_ne _ (by omega) k

private theorem reg_ne_l {q : Fin 100} (hq : 80 ≤ q.val) (k : Fin 16) : lb k ≠ q :=
  natBank_ne _ (by omega) k

/-- The invariant of the loop after `j` classes (`x₀` the data before the loop, `F₀` the frontier
before the loop, `Ab` the cells of one class). -/
def KInv (w : ℕ) (x₀ : Data 100) {N : ℕ} (Is : List (List ℕ)) (k : ℕ → List ℕ)
    (Λ : ℕ → LCoset N) (F₀ Ab : ℕ) (j : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, 80 ≤ q.val → q.val < 87 → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * Ab ∧ (∀ a < F₀, y.mem a = x₀.mem a) ∧
    ∃ vs : List (ℕ × ℕ), vs.length = j ∧ ObjSetChainAt y.mem (y.regs res) vs (y.regs frontier) ∧
      ∀ i (hi : i < vs.length), SetInstAt w y.mem (vs[vs.length - 1 - i]).1
        (objSetInstOf Λ k (Is.getD i [])) (y.regs frontier)

/-- The registers of the inputs and constants are not written by the body. -/
private theorem kept_ne {q : Fin 100} (h1 : 80 ≤ q.val) (h2 : q.val < 87) :
    q ≠ frontier ∧ q ≠ res ∧ q ≠ c ∧ q ≠ bB ∧ q ≠ nB ∧ q ≠ kb ∧ q ≠ sc ∧ q ≠ sl ∧ q ≠ rec ∧
      q ≠ t ∧ q ≠ t2 ∧ q ≠ cPn ∧ q ≠ cPs ∧ q ≠ cPds ∧ q ≠ cPd ∧ q ≠ cPdd ∧ q ≠ oPe ∧
      q ≠ oPk ∧ q ≠ oFr ∧ q ≠ lPsc ∧ q ≠ lFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro e; subst e; revert h1 h2; decide)

set_option maxHeartbeats 16000000 in
theorem class_step {w : ℕ} (hw : 2 ≤ w) {N : ℕ} {x₀ : Data 100} {Is : List (List ℕ)}
    {e : ℕ → ℕ × ℕ} {k : ℕ → List ℕ} {Λ : ℕ → LCoset N} {PCL VU VE F₀ T ℓ : ℕ}
    (hpcl : x₀.regs pcl = PCL) (hpvu : x₀.regs pvu = VU) (hpve : x₀.regs pve = VE)
    (hone : x₀.regs one = 1) (htwo : x₀.regs two = 2) (hzero : x₀.regs zero = 0)
    (hcl : CoSet.PairListListAt w x₀.mem PCL (Is.map (List.map e)) F₀)
    (hvu : VSetAt w x₀.mem VU (Finset.univ : Finset (Fin N)) F₀)
    (hve : VSetAt w x₀.mem VE (∅ : Finset (Fin N)) F₀)
    (he : ∀ I ∈ Is, ∀ j ∈ I, LCosetAt w x₀.mem (e j).1 (Λ j) F₀ ∧
      WordListAt w x₀.mem (e j).2 (k j) F₀ ∧ (k j).length ≤ ℓ)
    (hT : ∀ I ∈ Is, I.length ≤ T) (hfit : Fits w (F₀ + Is.length * bodyAlloc T))
    (y : Data 100) (hy : KInv w x₀ Is k Λ F₀ (bodyAlloc T) (y.regs c) y)
    (hlt : y.regs c < Is.length) :
    ∃ z, ExecWithin w body y z (bodyTime T ℓ) ∧
      KInv w x₀ Is k Λ F₀ (bodyAlloc T) (y.regs c + 1) z ∧ z.regs c = y.regs c + 1 := by
  obtain ⟨hkeep, hF₀F, hFhi, hlow, vs, hvsl, hch, hinst⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs c = j := ⟨_, rfl⟩
  rw [hj] at hFhi hvsl hlt ⊢
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, y.regs res = v := ⟨_, rfl⟩
  rw [hF] at hF₀F hFhi hch hinst
  rw [hR] at hch
  obtain ⟨I, hI⟩ : ∃ I, Is.getD j [] = I := ⟨_, rfl⟩
  have hIj : Is[j] = I := by rw [← hI, List.getD_eq_getElem]
  have hImem : I ∈ Is := hIj ▸ List.getElem_mem hlt
  have hIT : I.length ≤ T := hT I hImem
  have heI := he I hImem
  -- the fitting bound of this class
  set Ab := bodyAlloc T with hAb
  have hjAb : F + Ab ≤ F₀ + Is.length * Ab := by
    have := Nat.mul_le_mul_right Ab (show j + 1 ≤ Is.length by omega)
    rw [Nat.succ_mul] at this
    omega
  have hfitF : Fits w (F + Ab) := hfit.of_le hjAb
  -- the class in memory
  obtain ⟨hPCL, -, hcls⟩ := hcl
  rw [List.length_map] at hPCL
  obtain ⟨B, hB⟩ : ∃ v, x₀.mem (PCL + 1 + j) = v := ⟨_, rfl⟩
  have hblk : CoSet.PairListAt w x₀.mem B (I.map e) F₀ := by
    have := hcls j (by rw [List.length_map]; exact hlt)
    rwa [hB, List.getElem_map, hIj] at this
  have hBF₀ : B + 1 + 2 * I.length ≤ F₀ := by have := hblk.1; simpa using this
  have hnB : x₀.mem B = I.length := by have := hblk.2.1; simpa using this
  -- the registers and memory read
  have ypcl : y.regs pcl = PCL := by rw [hkeep pcl (by decide) (by decide), hpcl]
  have ypvu : y.regs pvu = VU := by rw [hkeep pvu (by decide) (by decide), hpvu]
  have ypve : y.regs pve = VE := by rw [hkeep pve (by decide) (by decide), hpve]
  have yone : y.regs one = 1 := by rw [hkeep one (by decide) (by decide), hone]
  have ytwo : y.regs two = 2 := by rw [hkeep two (by decide) (by decide), htwo]
  have yzero : y.regs zero = 0 := by rw [hkeep zero (by decide) (by decide), hzero]
  have yB : y.mem (PCL + 1 + j) = B := by rw [hlow _ (by omega), hB]
  have ynB : y.mem B = I.length := by rw [hlow _ (by omega), hnB]
  have hAbge : I.length + 1 + CoSet.OrdClassesW.alloc I.length + ObjSetLastW.alloc I.length + 6
      ≤ Ab := by
    rw [hAb]; unfold bodyAlloc
    have := CoSet.OrdClassesW.alloc_mono hIT
    have := ObjSetLastW.alloc_mono hIT
    omega
  have f1 : Fits w (PCL + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PCL + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (B + 2) := hfit.of_le (by omega)
  have f4 : Fits w (F + 1) := hfitF.of_le (by omega)
  unfold body
  wram_exec [ypcl, yone, hj, yB, ynB, hF, ytwo]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁n : x₁.regs cPn = I.length := by subst hx₁; wram_simp
  have x₁s : x₁.regs cPs = B + 2 := by subst hx₁; wram_simp
  have x₁ds : x₁.regs cPds = 2 := by subst hx₁; wram_simp [ytwo]
  have x₁d : x₁.regs cPd = F + 1 := by subst hx₁; wram_simp [hF, yone]
  have x₁dd : x₁.regs cPdd = 1 := by subst hx₁; wram_simp [yone]
  have x₁kb : x₁.regs kb = F := by subst hx₁; wram_simp [hF]
  have x₁bB : x₁.regs bB = B := by subst hx₁; wram_simp
  have x₁nB : x₁.regs nB = I.length := by subst hx₁; wram_simp
  have x₁res : x₁.regs res = R := by subst hx₁; wram_simp [hR]
  have x₁c : x₁.regs c = j := by subst hx₁; wram_simp [hj]
  have x₁keep : ∀ q : Fin 100, 80 ≤ q.val → q.val < 87 → x₁.regs q = x₀.regs q := by
    intro q h1 h2
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, -⟩ :=
      kept_ne h1 h2
    rw [← hkeep q h1 h2]
    subst hx₁; wram_simp
  have x₁mem : ∀ a, a ≠ F → x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have x₁F : x₁.mem F = I.length := by subst hx₁; wram_simp
  wram_call (ObjSetCopyW.exec_rename hw cb (natBank_injective _) x₁ (n := I.length) (S := B + 2)
    (DS := 2) (D := F + 1) (DD := 1) x₁n x₁s x₁ds x₁d x₁dd (by omega) (fun i hi => by omega)
    (hfit.of_le (by omega)) (hfitF.of_le (by omega)))
    with y₁ ⟨hcp₁, hcp₂, hout₁⟩
  have k₁ : ∀ q : Fin 100, 80 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (reg_ne_c hq)
  have y₁kb : y₁.regs kb = F := by rw [k₁ kb (by decide), x₁kb]
  have y₁bB : y₁.regs bB = B := by rw [k₁ bB (by decide), x₁bB]
  have y₁nB : y₁.regs nB = I.length := by rw [k₁ nB (by decide), x₁nB]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁keep one (by decide) (by decide), hone]
  have y₁low : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by
    rw [hcp₂ a (fun i _ => by omega), x₁mem a (by omega)]
  have y₁F : y₁.mem F = I.length := by rw [hcp₂ F (fun i _ => by omega), x₁F]
  have y₁keys : ∀ i < I.length, y₁.mem (F + 1 + i) = x₀.mem (B + 2 + 2 * i) := fun i hi => by
    have := hcp₁ i hi
    rw [Nat.one_mul] at this
    rw [this, x₁mem _ (by omega), hlow _ (by omega)]
  have y₁low₀ : ∀ a < F₀, y₁.mem a = x₀.mem a := fun a ha => by
    rw [y₁low a (by omega), hlow a ha]
  -- the keys of the class
  have hkeys : WordListListAt w y₁.mem F (I.map k) (F + 1 + I.length) := by
    refine objSet_wordListListAt_snd hblk (by simp) (fun i hi => ?_) y₁low₀ hF₀F
      (by simp) (by simpa using y₁F) (fun i hi => ?_)
    · simp only [List.getElem_map]
      have hi' : i < I.length := by simpa using hi
      exact (heI _ (List.getElem_mem hi')).2.1
    · exact y₁keys i (by simpa using hi)
  have hℓ : ∀ s ∈ I.map k, s.length ≤ ℓ := by
    intro s hs
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hs
    exact (heI j' hj').2.2
  have f5 : Fits w (F + 1 + I.length) := hfitF.of_le (by omega)
  wram_exec [y₁kb, y₁bB, y₁nB, y₁one]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂pe : x₂.regs oPe = B := by subst hx₂; wram_simp [y₁bB]
  have x₂pk : x₂.regs oPk = F := by subst hx₂; wram_simp [y₁kb]
  have x₂fr : x₂.regs oFr = F + 1 + I.length := by subst hx₂; wram_simp [y₁kb, y₁nB, y₁one]
  have x₂keep : ∀ q : Fin 100, 80 ≤ q.val → q.val < 87 → x₂.regs q = x₀.regs q := by
    intro q h1 h2
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
      n19, -⟩ := kept_ne h1 h2
    rw [← x₁keep q h1 h2, ← k₁ q h1]
    subst hx₂; wram_simp
  have x₂res : x₂.regs res = R := by
    rw [show x₂.regs res = y₁.regs res by subst hx₂; wram_simp, k₁ res (by decide), x₁res]
  have x₂c : x₂.regs c = j := by
    rw [show x₂.regs c = y₁.regs c by subst hx₂; wram_simp, k₁ c (by decide), x₁c]
  wram_call (CoSet.OrdClassesW.exec_rename hw ob (natBank_injective _) x₂ (es := I.map e)
    (ks := I.map k) (f := F + 1 + I.length) (ℓ := ℓ) x₂fr
    (by rw [x₂pe, em₂]; exact ((hblk.mono_mem y₁low₀).mono (by omega)))
    (by rw [x₂pk, em₂]; exact hkeys) (by simp) hℓ
    (hfitF.of_le (by rw [List.length_map]; omega)))
    with y₂ ⟨hlo₂, hcl₂, hhi₂, hmem₂, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 100, 80 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (reg_ne_o hq)
  obtain ⟨S₂, hS₂⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oFr = v := ⟨_, rfl⟩
  rw [objSet_ordClasses_zip_map e k I, hS₂, hF₂] at hcl₂
  rw [hS₂] at hlo₂
  rw [hF₂, List.length_map] at hhi₂
  have hS₂F₂ : S₂ ≤ F₂ := by have := hcl₂.1; omega
  have y₂low : ∀ a < F + 1 + I.length, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  set L := (ordClasses k I).map (List.map e) with hLdef
  have hLlen : L.length = (ordClasses k I).length := by rw [hLdef, List.length_map]
  have hnsc : L.length ≤ I.length := hLlen ▸ length_ordClasses_le k I
  have hne : ∀ i (hi : i < L.length), L[i] ≠ [] := by
    intro i hi
    have hi' : i < (ordClasses k I).length := by rwa [← hLlen]
    have := objSet_ne_nil_of_mem_ordClasses (List.getElem_mem hi')
    simp only [hLdef, List.getElem_map, ne_eq, List.map_eq_nil_iff]
    exact this
  have hLa : ObjSetLastW.alloc L.length ≤ ObjSetLastW.alloc I.length :=
    ObjSetLastW.alloc_mono hnsc
  wram_exec [hS₂, hF₂]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃psc : x₃.regs lPsc = S₂ := by subst hx₃; wram_simp [hS₂]
  have x₃fr : x₃.regs lFr = F₂ := by subst hx₃; wram_simp [hF₂]
  have x₃keep : ∀ q : Fin 100, 80 ≤ q.val → q.val < 87 → x₃.regs q = x₀.regs q := by
    intro q h1 h2
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
      n19, n20, n21⟩ := kept_ne h1 h2
    rw [← x₂keep q h1 h2, ← k₂ q h1]
    subst hx₃; wram_simp
  have x₃res : x₃.regs res = R := by
    rw [show x₃.regs res = y₂.regs res by subst hx₃; wram_simp, k₂ res (by decide), x₂res]
  have x₃c : x₃.regs c = j := by
    rw [show x₃.regs c = y₂.regs c by subst hx₃; wram_simp, k₂ c (by decide), x₂c]
  wram_call (ObjSetLastW.exec_rename hw lb (natBank_injective _) x₃ (L := L) (f := F₂) x₃fr
    (by rw [x₃psc, em₃]; exact hcl₂) hne (hfitF.of_le (by omega)))
    with y₃ ⟨hres₃, hfr₃, hF₂₃, hent₃, hlow₃, hout₃⟩
  have k₃ : ∀ q : Fin 100, 80 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (reg_ne_l hq)
  have y₃pvu : y₃.regs pvu = VU := by
    rw [k₃ pvu (by decide), x₃keep pvu (by decide) (by decide), hpvu]
  have y₃pve : y₃.regs pve = VE := by
    rw [k₃ pve (by decide), x₃keep pve (by decide) (by decide), hpve]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide), x₃keep one (by decide) (by decide), hone]
  have y₃zero : y₃.regs zero = 0 := by
    rw [k₃ zero (by decide), x₃keep zero (by decide) (by decide), hzero]
  have y₃res : y₃.regs res = R := by rw [k₃ res (by decide), x₃res]
  have y₃c : y₃.regs c = j := by rw [k₃ c (by decide), x₃c]
  have y₃low : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hlow₃ a (by omega), em₃, y₂low a (by omega), y₁low a ha]
  have y₃low₀ : ∀ a < F₀, y₃.mem a = x₀.mem a := fun a ha => by
    rw [y₃low a (by omega), hlow a ha]
  set F₃ := F₂ + ObjSetLastW.alloc L.length with hF₃
  have hF₃Ab : F₃ + 6 ≤ F + Ab := by omega
  -- the new instance in the memory of `y₃`
  have hsl : SetListAt w y₃.mem F₂
      (((ordClasses k I).map fun I' => Λ (I'.getLastD 0)).map fun c => (c, c)) F₃ := by
    refine objSet_setListAt_last (e := e) (fun j' hj' => ?_) ?_ ?_ ?_
    · exact (((heI j' hj').1.mono_mem y₃low₀).mono (by omega))
    · rw [← hLlen]; unfold ObjSetLastW.alloc at hF₃; omega
    · rw [← hLlen]; exact hF₂₃
    · intro i hi
      exact hent₃ i (by rw [hLlen]; exact hi)
  have f6 : ∀ i ≤ 6, Fits w (F₃ + i) := fun i hi => hfitF.of_le (by omega)
  have g₁ : Fits w (F₃ + 1) := f6 1 (by omega)
  have g₂ : Fits w (F₃ + 1 + 1) := f6 2 (by omega)
  have g₃ : Fits w (F₃ + 1 + 1 + 1) := f6 3 (by omega)
  have g₄ : Fits w (F₃ + 1 + 1 + 1 + 1) := f6 4 (by omega)
  have g₅ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1) := f6 5 (by omega)
  have g₆ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1) := f6 6 (by omega)
  have g₇ : Fits w (j + 1) := hfit.of_le (by omega)
  have htime : ObjSetCopyW.time I.length + CoSet.OrdClassesW.time (I.map k).length ℓ +
      ObjSetLastW.time L.length ≤ ObjSetCopyW.time T + CoSet.OrdClassesW.time T ℓ +
        ObjSetLastW.time T := by
    have := ObjSetCopyW.time_mono hIT
    have := CoSet.OrdClassesW.time_mono (show (I.map k).length ≤ T by simpa using hIT)
      (le_refl ℓ)
    have := ObjSetLastW.time_mono (show L.length ≤ T by omega)
    omega
  have hbt : bodyTime T ℓ = ObjSetCopyW.time T + CoSet.OrdClassesW.time T ℓ +
      ObjSetLastW.time T + 48 := rfl
  have hm : (j + 1) * Ab = j * Ab + Ab := Nat.succ_mul j Ab
  have hF₂F₃ : F₂ ≤ F₃ := by omega
  have hFF₂ : F ≤ F₂ := by omega
  wram_exec [hres₃, hfr₃, y₃pvu, y₃pve, y₃one, y₃zero, y₃res, y₃c]
  refine ⟨⟨fun q h1 h2 => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    (F₃, 0) :: vs, by simp [hvsl], ?_, fun i hi => ?_⟩, by wram_simp⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, -⟩ := kept_ne h1 h2
    wram_simp
    rw [k₃ q h1, x₃keep q h1 h2]
  · wram_simp
    exact y₃low₀ a ha
  · refine ObjSetChainAt.cons (p := R) (by wram_simp; omega) (by wram_simp) (by wram_simp)
      (by wram_simp) ?_
    wram_simp
    exact (hch.mono_mem fun a ha => by sw19co_upd; exact y₃low a ha).mono (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < vs.length + 1 by simpa using hi) with hi' | hi'
    · rw [objSet_getElem_cons_sub (F₃, 0) vs hi']
      wram_simp
      exact ((hinst i hi').mono_mem fun a ha => by sw19co_upd; exact y₃low a ha).mono (by omega)
    · subst hi'
      rw [objSet_getElem_cons_last, hvsl, hI]
      refine ⟨by wram_simp; omega, ?_, ?_, ?_⟩
      · wram_simp
        exact (hsl.mono_mem fun a ha => by sw19co_upd).mono (by omega)
      · wram_simp
        exact (hvu.mono_mem fun a ha => by sw19co_upd; exact y₃low₀ a ha).mono (by omega)
      · wram_simp
        exact (hve.mono_mem fun a ha => by sw19co_upd; exact y₃low₀ a ha).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The instances of the classes on the word RAM.** With the classes `Is` stored as the lists of
the pairs `e j` at `pcl` (`PairListListAt`), the sets `univ` and `∅` at `pvu`, `pve`, every
`e j` (`j` in a class) a pointer to the answer `Λ j` and one to its key `k j` (of at most `ℓ`
words), all below the frontier `f`, and classes of at most `T` indices, the program writes the
chain of the instances `objSetInstOf Λ k I` of the classes (most recent first) at the frontier,
within `time |Is| T ℓ` instructions and `|Is| · bodyAlloc T` cells; memory below `f` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {N : ℕ} {Is : List (List ℕ)}
    {e : ℕ → ℕ × ℕ} {k : ℕ → List ℕ} {Λ : ℕ → LCoset N} {f T ℓ : ℕ}
    (hf : x.regs frontier = f)
    (hcl : CoSet.PairListListAt w x.mem (x.regs pcl) (Is.map (List.map e)) f)
    (hvu : VSetAt w x.mem (x.regs pvu) (Finset.univ : Finset (Fin N)) f)
    (hve : VSetAt w x.mem (x.regs pve) (∅ : Finset (Fin N)) f)
    (he : ∀ I ∈ Is, ∀ j ∈ I, LCosetAt w x.mem (e j).1 (Λ j) f ∧
      WordListAt w x.mem (e j).2 (k j) f ∧ (k j).length ≤ ℓ)
    (hT : ∀ I ∈ Is, I.length ≤ T) (hfit : Fits w (f + Is.length * bodyAlloc T)) :
    ∃ y, ExecWithin w program x y (time Is.length T ℓ) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + Is.length * bodyAlloc T ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∃ vs : List (ℕ × ℕ), vs.length = Is.length ∧
        ObjSetChainAt y.mem (y.regs res) vs (y.regs frontier) ∧
        ∀ i (hi : i < vs.length), SetInstAt w y.mem (vs[vs.length - 1 - i]).1
          (objSetInstOf Λ k (Is.getD i [])) (y.regs frontier) := by
  obtain ⟨PCL, hPCL⟩ : ∃ v, x.regs pcl = v := ⟨_, rfl⟩
  obtain ⟨VU, hVU⟩ : ∃ v, x.regs pvu = v := ⟨_, rfl⟩
  obtain ⟨VE, hVE⟩ : ∃ v, x.regs pve = v := ⟨_, rfl⟩
  rw [hPCL] at hcl
  rw [hVU] at hvu
  rw [hVE] at hve
  have hnc : x.mem PCL = Is.length := by have := hcl.2.1; simpa using this
  have f2 : Fits w 2 := objSet_fits_two hw
  have f1 : Fits w 1 := f2.of_le (by omega)
  unfold program
  wram_exec [hPCL, hnc]
  refine WP.name fun z hz => ?_
  have zmem : z.mem = x.mem := by subst hz; rfl
  have zpcl : z.regs pcl = PCL := by subst hz; wram_simp [hPCL]
  have zpvu : z.regs pvu = VU := by subst hz; wram_simp [hVU]
  have zpve : z.regs pve = VE := by subst hz; wram_simp [hVE]
  have zone : z.regs one = 1 := by subst hz; wram_simp
  have ztwo : z.regs two = 2 := by subst hz; wram_simp
  have zzero : z.regs zero = 0 := by subst hz; wram_simp
  have znc : z.regs nc = Is.length := by subst hz; wram_simp [hPCL, hnc]
  have zc : z.regs c = 0 := by subst hz; wram_simp
  have zfr : z.regs frontier = f := by subst hz; wram_simp [hf]
  have zres : z.regs res = 0 := by subst hz; wram_simp
  have hI₀ : KInv w z Is k Λ f (bodyAlloc T) (z.regs c) z := by
    rw [zc]
    refine ⟨fun _ _ _ => rfl, by rw [zfr], by rw [zfr]; omega, fun _ _ => rfl, [], rfl,
      trivial, fun i hi => absurd hi (by simp)⟩
  obtain ⟨y, hy, ⟨-, hylo, hyhi, hylow, vs, hvsl, hych, hyinst⟩, -⟩ :=
    ExecWithin.loop_count (index := c) (limit := nc) (N := Is.length) (T := bodyTime T ℓ)
      (body := body) (KInv w z Is k Λ f (bodyAlloc T))
      (fun y hy => by rw [hy.1 nc (by decide) (by decide), znc])
      (fun y hy hlt => class_step hw zpcl zpvu zpve zone ztwo zzero (by rw [zmem]; exact hcl)
        (by rw [zmem]; exact hvu) (by rw [zmem]; exact hve) (by rw [zmem]; exact he) hT hfit
        y hy hlt) (by omega) hI₀
  rw [zc, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  exact ⟨by unfold time; omega, hylo, hyhi, fun a ha => by rw [hylow a ha, zmem], vs, hvsl,
    hych, hyinst⟩

/-- `ObjSetClassW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 100 → Fin r) (hg : g.Injective) (x : Data r)
    {N : ℕ} {Is : List (List ℕ)} {e : ℕ → ℕ × ℕ} {k : ℕ → List ℕ} {Λ : ℕ → LCoset N}
    {f T ℓ : ℕ} (hf : x.regs (g frontier) = f)
    (hcl : CoSet.PairListListAt w x.mem (x.regs (g pcl)) (Is.map (List.map e)) f)
    (hvu : VSetAt w x.mem (x.regs (g pvu)) (Finset.univ : Finset (Fin N)) f)
    (hve : VSetAt w x.mem (x.regs (g pve)) (∅ : Finset (Fin N)) f)
    (he : ∀ I ∈ Is, ∀ j ∈ I, LCosetAt w x.mem (e j).1 (Λ j) f ∧
      WordListAt w x.mem (e j).2 (k j) f ∧ (k j).length ≤ ℓ)
    (hT : ∀ I ∈ Is, I.length ≤ T) (hfit : Fits w (f + Is.length * bodyAlloc T)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Is.length T ℓ) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + Is.length * bodyAlloc T ∧ (∀ a < f, y.mem a = x.mem a) ∧
      (∃ vs : List (ℕ × ℕ), vs.length = Is.length ∧
        ObjSetChainAt y.mem (y.regs (g res)) vs (y.regs (g frontier)) ∧
        ∀ i (hi : i < vs.length), SetInstAt w y.mem (vs[vs.length - 1 - i]).1
          (objSetInstOf Λ k (Is.getD i [])) (y.regs (g frontier))) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hcl hvu hve he hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end ObjSetClassW

end ShortestVectorLIP.WordRAM.SW19W
