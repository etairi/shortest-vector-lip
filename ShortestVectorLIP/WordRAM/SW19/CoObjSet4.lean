import ShortestVectorLIP.WordRAM.SW19.CoObjSet3

/-!
# [SW19, Theorem 17] on the word RAM: the instances of the set case from the keys (M9, W6)

The part of the set case of CL_Object after its entries (`ObjSetFin`) that follows the keys:
`ObjSetTailW`, from the answers `Λs` of the entries (`LCosetListAt`) and the arrays of the keys
`kf j` (of the entries relabeled by their answers) and `k2 j` (of the answers), builds the array
of the instances of CL_Set `(ordClasses kf (range t)).map (objSetInstOf Λ k2)`
(`ObjInstListAt`): the pairs `(→Λⱼ, →k2ⱼ)` (two `ObjSetCopyW`), their ordered partition by `kf`
(`OrdClassesW`), the sets `univ` and `∅` (`ObjSetFillW`), the instances of the classes
(`ObjSetClassW`, a chain) and the array of the chain (`ObjSetRevW`). The program does not call the
membership oracle. It proves no numbered statement of [SW19] or of the paper.

Registers `Fin 120`: the bank `0, …, 99`, the inputs and scratch registers from `100`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

/-- Every class of an ordered partition is at most as long as the list. -/
theorem objSet_length_le_of_mem_ordClasses {α : Type} {key : α → List ℕ} {l c : List α}
    (hc : c ∈ ordClasses key l) : c.length ≤ l.length := by
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
  exact List.length_filter_le _ _

namespace ObjSetTailW

/-- The bank of `ObjSetClassW`. -/
abbrev kb : Fin 100 → Fin 120 := natBank (k := 100) (n := 120) (by norm_num)
/-- The bank of `OrdClassesW`. -/
abbrev ob : Fin 80 → Fin 120 := natBank (k := 80) (n := 120) (by norm_num)
/-- The bank of `ObjSetCopyW`. -/
abbrev cb : Fin 12 → Fin 120 := natBank (k := 12) (n := 120) (by norm_num)
/-- The bank of `ObjSetFillW`. -/
abbrev fb : Fin 12 → Fin 120 := natBank (k := 12) (n := 120) (by norm_num)
/-- The bank of `ObjSetRevW`. -/
abbrev rb : Fin 16 → Fin 120 := natBank (k := 16) (n := 120) (by norm_num)

/-- Bank register: `ObjSetClassW.pcl`. -/
abbrev lPcl : Fin 120 := kb ObjSetClassW.pcl
/-- Bank register: `ObjSetClassW.pvu`. -/
abbrev lPvu : Fin 120 := kb ObjSetClassW.pvu
/-- Bank register: `ObjSetClassW.pve`. -/
abbrev lPve : Fin 120 := kb ObjSetClassW.pve
/-- Bank register: `ObjSetClassW.frontier`. -/
abbrev lFr : Fin 120 := kb ObjSetClassW.frontier
/-- Bank register: `ObjSetClassW.res`. -/
abbrev lRes : Fin 120 := kb ObjSetClassW.res
/-- Bank register: `OrdClassesW.pe`. -/
abbrev oPe : Fin 120 := ob CoSet.OrdClassesW.pe
/-- Bank register: `OrdClassesW.pk`. -/
abbrev oPk : Fin 120 := ob CoSet.OrdClassesW.pk
/-- Bank register: `OrdClassesW.frontier`. -/
abbrev oFr : Fin 120 := ob CoSet.OrdClassesW.frontier
/-- Bank register: `OrdClassesW.res`. -/
abbrev oRes : Fin 120 := ob CoSet.OrdClassesW.res
/-- Bank register: `ObjSetCopyW.pn`. -/
abbrev cPn : Fin 120 := cb ObjSetCopyW.pn
/-- Bank register: `ObjSetCopyW.ps`. -/
abbrev cPs : Fin 120 := cb ObjSetCopyW.ps
/-- Bank register: `ObjSetCopyW.pds`. -/
abbrev cPds : Fin 120 := cb ObjSetCopyW.pds
/-- Bank register: `ObjSetCopyW.pd`. -/
abbrev cPd : Fin 120 := cb ObjSetCopyW.pd
/-- Bank register: `ObjSetCopyW.pdd`. -/
abbrev cPdd : Fin 120 := cb ObjSetCopyW.pdd
/-- Bank register: `ObjSetFillW.pn`. -/
abbrev fPn : Fin 120 := fb ObjSetFillW.pn
/-- Bank register: `ObjSetFillW.pv`. -/
abbrev fPv : Fin 120 := fb ObjSetFillW.pv
/-- Bank register: `ObjSetFillW.frontier`. -/
abbrev fFr : Fin 120 := fb ObjSetFillW.frontier
/-- Bank register: `ObjSetFillW.res`. -/
abbrev fRes : Fin 120 := fb ObjSetFillW.res
/-- Bank register: `ObjSetRevW.pc`. -/
abbrev vPc : Fin 120 := rb ObjSetRevW.pc
/-- Bank register: `ObjSetRevW.pn`. -/
abbrev vPn : Fin 120 := rb ObjSetRevW.pn
/-- Bank register: `ObjSetRevW.frontier`. -/
abbrev vFr : Fin 120 := rb ObjSetRevW.frontier
/-- Bank register: `ObjSetRevW.res`. -/
abbrev vRes : Fin 120 := rb ObjSetRevW.res

/-- Input: the answers (`LCosetListAt`; kept). -/
abbrev pa : Fin 120 := 100
/-- Input: the keys `kf` (`WordListListAt`; kept). -/
abbrev pka : Fin 120 := 101
/-- Input: the keys `k2` (`WordListListAt`; kept). -/
abbrev pkb : Fin 120 := 102
/-- Input: the degree `N` (kept). -/
abbrev pn : Fin 120 := 103
/-- Input: the number `t` of entries (kept). -/
abbrev pt : Fin 120 := 104
/-- The frontier. -/
abbrev frontier : Fin 120 := 105
/-- Output: the array of the instances. -/
abbrev res : Fin 120 := 106
/-- Constant one. -/
abbrev one : Fin 120 := 107
/-- Constant two. -/
abbrev two : Fin 120 := 108
/-- Constant zero. -/
abbrev zero : Fin 120 := 109
/-- The pairs `(→Λⱼ, →k2ⱼ)`. -/
abbrev ea : Fin 120 := 110
/-- The classes. -/
abbrev cl : Fin 120 := 111
/-- The set `univ`. -/
abbrev vu : Fin 120 := 112
/-- The set `∅`. -/
abbrev ve : Fin 120 := 113
/-- The chain of the instances. -/
abbrev ich : Fin 120 := 114
/-- The number of classes. -/
abbrev nc : Fin 120 := 115
/-- Address scratch. -/
abbrev tt : Fin 120 := 116

/-- `ObjSetClassW` in the bank. -/
def classCode : Code .standard 120 := ObjSetClassW.program.rename kb
/-- `OrdClassesW` in the bank. -/
def ordCode : Code .standard 120 := CoSet.OrdClassesW.program.rename ob
/-- `ObjSetCopyW` in the bank. -/
def copyCode : Code .standard 120 := ObjSetCopyW.program.rename cb
/-- `ObjSetFillW` in the bank. -/
def fillCode : Code .standard 120 := ObjSetFillW.program.rename fb
/-- `ObjSetRevW` in the bank. -/
def revCode : Code .standard 120 := ObjSetRevW.program.rename rb

/-- **The instances of the set case from the keys.** -/
def program : Code .standard 120 := ram[
  one ← #1; two ← #2; zero ← #0;
  ea ← frontier; *ea ← pt;
  cPn ← pt; tt ← pa + one; cPs ← tt; cPds ← one; tt ← ea + one; cPd ← tt; cPdd ← two;
  ⟪copyCode⟫;
  cPn ← pt; tt ← pkb + one; cPs ← tt; cPds ← one; tt ← ea + two; cPd ← tt; cPdd ← two;
  ⟪copyCode⟫;
  tt ← ea + one; tt ← tt + pt; tt ← tt + pt; frontier ← tt;
  oPe ← ea; oPk ← pka; oFr ← frontier; ⟪ordCode⟫; cl ← oRes; frontier ← oFr;
  fPn ← pn; fPv ← one; fFr ← frontier; ⟪fillCode⟫; vu ← fRes; frontier ← fFr;
  fPn ← pn; fPv ← zero; fFr ← frontier; ⟪fillCode⟫; ve ← fRes; frontier ← fFr;
  lPcl ← cl; lPvu ← vu; lPve ← ve; lFr ← frontier; ⟪classCode⟫; ich ← lRes; frontier ← lFr;
  nc ← *cl; vPc ← ich; vPn ← nc; vFr ← frontier; ⟪revCode⟫; res ← vRes; frontier ← vFr ]

/-- The instruction bound, for the degree `N`, `t` entries and keys of at most `ℓ` words. -/
def time (N t ℓ : ℕ) : ℕ :=
  2 * ObjSetCopyW.time t + CoSet.OrdClassesW.time t ℓ + 2 * ObjSetFillW.time N +
    ObjSetClassW.time t t ℓ + ObjSetRevW.time t + 60

/-- The cells written, for the degree `N` and `t` entries. -/
def alloc (N t : ℕ) : ℕ :=
  1 + 2 * t + CoSet.OrdClassesW.alloc t + 2 * ObjSetFillW.alloc N +
    t * ObjSetClassW.bodyAlloc t + ObjSetRevW.alloc t

theorem time_mono {N N' t t' ℓ ℓ' : ℕ} (hN : N ≤ N') (ht : t ≤ t') (hℓ : ℓ ≤ ℓ') :
    time N t ℓ ≤ time N' t' ℓ' := by
  unfold time
  have := ObjSetCopyW.time_mono ht
  have := CoSet.OrdClassesW.time_mono ht hℓ
  have := ObjSetClassW.time_mono ht ht hℓ
  have : ObjSetFillW.time N ≤ ObjSetFillW.time N' := by unfold ObjSetFillW.time; omega
  have : ObjSetRevW.time t ≤ ObjSetRevW.time t' := by unfold ObjSetRevW.time; omega
  omega

theorem alloc_mono {N N' t t' : ℕ} (hN : N ≤ N') (ht : t ≤ t') : alloc N t ≤ alloc N' t' := by
  unfold alloc
  have := CoSet.OrdClassesW.alloc_mono ht
  have : t * ObjSetClassW.bodyAlloc t ≤ t' * ObjSetClassW.bodyAlloc t' :=
    Nat.mul_le_mul ht (ObjSetClassW.bodyAlloc_mono ht)
  have : ObjSetFillW.alloc N ≤ ObjSetFillW.alloc N' := by unfold ObjSetFillW.alloc; omega
  have : ObjSetRevW.alloc t ≤ ObjSetRevW.alloc t' := by unfold ObjSetRevW.alloc; omega
  omega

private theorem reg_ne {q : Fin 120} (hq : 100 ≤ q.val) {k : ℕ} {h : k ≤ 120} (hk : k ≤ 100)
    (i : Fin k) : natBank h i ≠ q :=
  natBank_ne _ (by omega) i

set_option maxHeartbeats 32000000 in
/-- **The instances of the set case on the word RAM.** With the answers `Λs` (`|Λs| = t`) at `pa`
(`LCosetListAt`), the keys `kf j` and `k2 j` (`j < t`, at most `ℓ` words) at `pka`, `pkb`
(`WordListListAt`), `N` at `pn` and `t` at `pt`, all below the frontier `f`, the program writes
the array of the instances `(ordClasses kf (range t)).map (objSetInstOf Λ k2)` (`ObjInstListAt`,
`Λ j = Λs.getD j (1, [])`) at the address left in `res`, within `time N t ℓ` instructions and
`alloc N t` cells; memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {N t f ℓ : ℕ} {Λs : List (LCoset N)}
    {kf k2 : ℕ → List ℕ} (hf : x.regs frontier = f) (hN : x.regs pn = N) (ht : x.regs pt = t)
    (hA : LCosetListAt w x.mem (x.regs pa) Λs f) (hlen : Λs.length = t)
    (hKA : WordListListAt w x.mem (x.regs pka) ((List.range t).map kf) f)
    (hKB : WordListListAt w x.mem (x.regs pkb) ((List.range t).map k2) f)
    (hℓ : ∀ j < t, (kf j).length ≤ ℓ ∧ (k2 j).length ≤ ℓ) (hfit : Fits w (f + alloc N t)) :
    ∃ y, ExecWithin w program x y (time N t ℓ) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc N t ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ObjInstListAt w y.mem (y.regs res)
        ((ordClasses kf (List.range t)).map (objSetInstOf (fun j => Λs.getD j (1, [])) k2))
        (y.regs frontier) := by
  obtain ⟨A, hA'⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨KA, hKA'⟩ : ∃ v, x.regs pka = v := ⟨_, rfl⟩
  obtain ⟨KB, hKB'⟩ : ∃ v, x.regs pkb = v := ⟨_, rfl⟩
  rw [hA'] at hA
  rw [hKA'] at hKA
  rw [hKB'] at hKB
  have hAf : A + 1 + t ≤ f := by have := hA.1; omega
  have hKBf : KB + 1 + t ≤ f := by have := hKB.1; simpa using this
  set e : ℕ → ℕ × ℕ := fun j => (x.mem (A + 1 + j), x.mem (KB + 1 + j)) with hedef
  set Is := ordClasses kf (List.range t) with hIsdef
  have hIsl : Is.length ≤ t := by simpa using length_ordClasses_le kf (List.range t)
  have hal : alloc N t = 1 + 2 * t + CoSet.OrdClassesW.alloc t + 2 * ObjSetFillW.alloc N +
      t * ObjSetClassW.bodyAlloc t + ObjSetRevW.alloc t := rfl
  have hIsA : Is.length * ObjSetClassW.bodyAlloc t ≤ t * ObjSetClassW.bodyAlloc t :=
    Nat.mul_le_mul_right _ hIsl
  have hfa : ObjSetFillW.alloc N = N + 1 := rfl
  have hra : ObjSetRevW.alloc t = 2 * t + 2 := rfl
  have f2 : Fits w 2 := objSet_fits_two hw
  have f1 : Fits w 1 := f2.of_le (by omega)
  have fA : Fits w (A + 1) := hfit.of_le (by omega)
  have fF1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (f + 2) := hfit.of_le (by omega)
  have fKB : Fits w (KB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, ht, hA']
  refine WP.name fun x₁ hx₁ => ?_
  have x₁n : x₁.regs cPn = t := by subst hx₁; wram_simp [ht]
  have x₁s : x₁.regs cPs = A + 1 := by subst hx₁; wram_simp [hA']
  have x₁ds : x₁.regs cPds = 1 := by subst hx₁; wram_simp
  have x₁d : x₁.regs cPd = f + 1 := by subst hx₁; wram_simp [hf]
  have x₁dd : x₁.regs cPdd = 2 := by subst hx₁; wram_simp
  have x₁pt : x₁.regs pt = t := by subst hx₁; wram_simp [ht]
  have x₁pn : x₁.regs pn = N := by subst hx₁; wram_simp [hN]
  have x₁pka : x₁.regs pka = KA := by subst hx₁; wram_simp [hKA']
  have x₁pkb : x₁.regs pkb = KB := by subst hx₁; wram_simp [hKB']
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁ea : x₁.regs ea = f := by subst hx₁; wram_simp [hf]
  have x₁mem : ∀ a, a ≠ f → x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have x₁F : x₁.mem f = t := by subst hx₁; wram_simp [hf, ht]
  -- the first words: pointers to the answers
  wram_call (ObjSetCopyW.exec_rename hw cb (natBank_injective _) x₁ (n := t) (S := A + 1)
    (DS := 1) (D := f + 1) (DD := 2) x₁n x₁s x₁ds x₁d x₁dd (by omega) (fun i hi => by omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    with y₁ ⟨hc₁, hc₁', hout₁⟩
  have k₁ : ∀ q : Fin 120, 100 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (reg_ne hq (by norm_num))
  have y₁pt : y₁.regs pt = t := by rw [k₁ pt (by decide), x₁pt]
  have y₁pkb : y₁.regs pkb = KB := by rw [k₁ pkb (by decide), x₁pkb]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁ea : y₁.regs ea = f := by rw [k₁ ea (by decide), x₁ea]
  wram_exec [y₁pt, y₁pkb, y₁one, y₁two, y₁ea]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂n : x₂.regs cPn = t := by subst hx₂; wram_simp [y₁pt]
  have x₂s : x₂.regs cPs = KB + 1 := by subst hx₂; wram_simp [y₁pkb, y₁one]
  have x₂ds : x₂.regs cPds = 1 := by subst hx₂; wram_simp [y₁one]
  have x₂d : x₂.regs cPd = f + 2 := by subst hx₂; wram_simp [y₁ea, y₁two]
  have x₂dd : x₂.regs cPdd = 2 := by subst hx₂; wram_simp [y₁two]
  have x₂k : ∀ q : Fin 120, 100 ≤ q.val → q ≠ tt → x₂.regs q = y₁.regs q := by
    intro q hq h₁
    have n₁ : q ≠ cPn := (reg_ne hq (by norm_num) _).symm
    have n₂ : q ≠ cPs := (reg_ne hq (by norm_num) _).symm
    have n₃ : q ≠ cPds := (reg_ne hq (by norm_num) _).symm
    have n₄ : q ≠ cPd := (reg_ne hq (by norm_num) _).symm
    have n₅ : q ≠ cPdd := (reg_ne hq (by norm_num) _).symm
    subst hx₂; wram_simp
  -- the second words: pointers to the keys of the answers
  wram_call (ObjSetCopyW.exec_rename hw cb (natBank_injective _) x₂ (n := t) (S := KB + 1)
    (DS := 1) (D := f + 2) (DD := 2) x₂n x₂s x₂ds x₂d x₂dd (by omega) (fun i hi => by omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    with y₂ ⟨hc₂, hc₂', hout₂⟩
  have k₂ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ tt → y₂.regs q = x₁.regs q := fun q hq h₁ => by
    rw [hout₂ q (reg_ne hq (by norm_num)), x₂k q hq h₁, k₁ q hq]
  have y₂ea : y₂.regs ea = f := by rw [k₂ ea (by decide) (by decide), x₁ea]
  have y₂pt : y₂.regs pt = t := by rw [k₂ pt (by decide) (by decide), x₁pt]
  have y₂pka : y₂.regs pka = KA := by rw [k₂ pka (by decide) (by decide), x₁pka]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide), x₁one]
  -- the memory after the two copies
  have y₂low : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hc₂' a (fun i _ => by omega), em₂, hc₁' a (fun i _ => by omega), x₁mem a (by omega)]
  have y₂F : y₂.mem f = t := by
    rw [hc₂' f (fun i _ => by omega), em₂, hc₁' f (fun i _ => by omega), x₁F]
  have y₂e1 : ∀ i < t, y₂.mem (f + 1 + 2 * i) = x.mem (A + 1 + i) := fun i hi => by
    rw [hc₂' _ (fun i' _ => by omega), em₂, hc₁ i hi, Nat.one_mul, x₁mem _ (by omega)]
  have y₂e2 : ∀ i < t, y₂.mem (f + 2 + 2 * i) = x.mem (KB + 1 + i) := fun i hi => by
    rw [hc₂ i hi, Nat.one_mul, em₂, hc₁' _ (fun i' _ => by omega), x₁mem _ (by omega)]
  have hes : CoSet.PairListAt w y₂.mem f ((List.range t).map e) (f + 1 + t + t) :=
    objSet_pairListAt_zip (by omega) y₂F y₂e1 y₂e2
  have fT : Fits w (f + 1 + t) := hfit.of_le (by omega)
  have fT2 : Fits w (f + 1 + t + t) := hfit.of_le (by omega)
  wram_exec [y₂ea, y₂pt, y₂pka, y₂one]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃pe : x₃.regs oPe = f := by subst hx₃; wram_simp [y₂ea]
  have x₃pk : x₃.regs oPk = KA := by subst hx₃; wram_simp [y₂pka]
  have x₃fr : x₃.regs oFr = f + 1 + t + t := by subst hx₃; wram_simp [y₂ea, y₂pt, y₂one]
  have x₃k : ∀ q : Fin 120, 100 ≤ q.val → q ≠ tt → q ≠ frontier → x₃.regs q = x₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ oPe := (reg_ne hq (by norm_num) _).symm
    have n₂ : q ≠ oPk := (reg_ne hq (by norm_num) _).symm
    have n₃ : q ≠ oFr := (reg_ne hq (by norm_num) _).symm
    rw [← k₂ q hq h₁]
    subst hx₃; wram_simp
  -- the classes of the indices
  wram_call (CoSet.OrdClassesW.exec_rename hw ob (natBank_injective _) x₃
    (es := (List.range t).map e) (ks := (List.range t).map kf) (f := f + 1 + t + t) (ℓ := ℓ)
    x₃fr (by rw [x₃pe, em₃]; exact hes)
    (by rw [x₃pk, em₃]; exact (hKA.mono_mem y₂low).mono (by omega)) (by simp)
    (fun s hs => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
      exact (hℓ j (List.mem_range.1 hj)).1)
    (hfit.of_le (by simp only [List.length_map, List.length_range]; omega)))
    with y₃ ⟨hlo₃, hcl₃, hhi₃, hmem₃, -, -, hout₃⟩
  have k₃ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ tt → q ≠ frontier → y₃.regs q = x₁.regs q :=
    fun q hq h₁ h₂ => by rw [hout₃ q (reg_ne hq (by norm_num)), x₃k q hq h₁ h₂]
  obtain ⟨S₃, hS₃⟩ : ∃ v, y₃.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs oFr = v := ⟨_, rfl⟩
  rw [objSet_ordClasses_zip_map e kf (List.range t), hS₃, hF₃] at hcl₃
  rw [hS₃] at hlo₃
  rw [hF₃] at hhi₃
  simp only [List.length_map, List.length_range] at hhi₃
  have hS₃F₃ : S₃ ≤ F₃ := by have := hcl₃.1; omega
  have y₃low : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, y₂low a ha]
  have y₃pn : y₃.regs pn = N := by rw [k₃ pn (by decide) (by decide) (by decide), x₁pn]
  have y₃one : y₃.regs one = 1 := by rw [k₃ one (by decide) (by decide) (by decide), x₁one]
  have y₃zero : y₃.regs zero = 0 := by rw [k₃ zero (by decide) (by decide) (by decide), x₁zero]
  have hFS : f + 1 + t + t ≤ F₃ := le_trans hlo₃ hS₃F₃
  have fN : Fits w (F₃ + N + 1 + N + 1) := hfit.of_le (by omega)
  -- the set `univ`
  wram_exec [hS₃, hF₃, y₃pn, y₃one]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have x₄fr : x₄.regs fFr = F₃ := by subst hx₄; wram_simp [hF₃]
  have x₄pn : x₄.regs fPn = N := by subst hx₄; wram_simp [y₃pn]
  have x₄pv : x₄.regs fPv = 1 := by subst hx₄; wram_simp [y₃one]
  have x₄cl : x₄.regs cl = S₃ := by subst hx₄; wram_simp [hS₃]
  have x₄k : ∀ q : Fin 120, 100 ≤ q.val → q ≠ tt → q ≠ frontier → q ≠ cl →
      x₄.regs q = x₁.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ fPn := (reg_ne hq (by norm_num) _).symm
    have n₂ : q ≠ fPv := (reg_ne hq (by norm_num) _).symm
    have n₃ : q ≠ fFr := (reg_ne hq (by norm_num) _).symm
    rw [← k₃ q hq h₁ h₂]
    subst hx₄; wram_simp
  wram_call (ObjSetFillW.exec_rename fb (natBank_injective _) x₄ (N := N) (v := 1) (f := F₃)
    x₄fr x₄pn x₄pv (hfit.of_le (by omega)))
    with y₄ ⟨hres₄, hfr₄, hF₄, hent₄, hlow₄, -, -, hout₄⟩
  have k₄ : ∀ q : Fin 120, 100 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (reg_ne hq (by norm_num))
  have y₄pn : y₄.regs pn = N := by
    rw [k₄ pn (by decide), x₄k pn (by decide) (by decide) (by decide) (by decide), x₁pn]
  have y₄zero : y₄.regs zero = 0 := by
    rw [k₄ zero (by decide), x₄k zero (by decide) (by decide) (by decide) (by decide), x₁zero]
  have y₄cl : y₄.regs cl = S₃ := by rw [k₄ cl (by decide), x₄cl]
  rw [hfa] at hfr₄
  -- the set `∅`
  wram_exec [hres₄, hfr₄, y₄pn, y₄zero]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have x₅fr : x₅.regs fFr = F₃ + (N + 1) := by subst hx₅; wram_simp [hfr₄]
  have x₅pn : x₅.regs fPn = N := by subst hx₅; wram_simp [y₄pn]
  have x₅pv : x₅.regs fPv = 0 := by subst hx₅; wram_simp [y₄zero]
  have x₅vu : x₅.regs vu = F₃ := by subst hx₅; wram_simp [hres₄]
  have x₅cl : x₅.regs cl = S₃ := by
    rw [show x₅.regs cl = y₄.regs cl by subst hx₅; wram_simp, y₄cl]
  wram_call (ObjSetFillW.exec_rename fb (natBank_injective _) x₅ (N := N) (v := 0)
    (f := F₃ + (N + 1)) x₅fr x₅pn x₅pv (hfit.of_le (by omega)))
    with y₅ ⟨hres₅, hfr₅, hF₅, hent₅, hlow₅, -, -, hout₅⟩
  have k₅ : ∀ q : Fin 120, 100 ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q (reg_ne hq (by norm_num))
  have y₅vu : y₅.regs vu = F₃ := by rw [k₅ vu (by decide), x₅vu]
  have y₅cl : y₅.regs cl = S₃ := by rw [k₅ cl (by decide), x₅cl]
  rw [hfa] at hfr₅
  -- the memory before the classes
  have y₅low₃ : ∀ a < F₃, y₅.mem a = y₃.mem a := fun a ha => by
    rw [hlow₅ a (by omega), em₅, hlow₄ a ha, em₄]
  have y₅low : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [y₅low₃ a (by omega), y₃low a ha]
  have hcl₆ : CoSet.PairListListAt w y₅.mem S₃ (Is.map (List.map e))
      (F₃ + (N + 1) + (N + 1)) := (hcl₃.mono_mem y₅low₃).mono (by omega)
  have hvu₆ : VSetAt w y₅.mem F₃ (Finset.univ : Finset (Fin N)) (F₃ + (N + 1) + (N + 1)) :=
    ObjSetFillW.vsetAt_univ_of_fill (by omega)
      (by rw [hlow₅ F₃ (by omega), em₅, hF₄])
      (fun i hi => by rw [hlow₅ _ (by omega), em₅, hent₄ i hi])
  have hve₆ : VSetAt w y₅.mem (F₃ + (N + 1)) (∅ : Finset (Fin N)) (F₃ + (N + 1) + (N + 1)) :=
    ObjSetFillW.vsetAt_empty_of_fill (by omega) hF₅ hent₅
  have he₆ : ∀ I ∈ Is, ∀ j ∈ I, LCosetAt w y₅.mem (e j).1 (Λs.getD j (1, []))
      (F₃ + (N + 1) + (N + 1)) ∧
      WordListAt w y₅.mem (e j).2 (k2 j) (F₃ + (N + 1) + (N + 1)) ∧ (k2 j).length ≤ ℓ := by
    intro I hI j hj
    have hjt : j < t := List.mem_range.1 (mem_of_mem_ordClasses hI hj)
    refine ⟨?_, ?_, (hℓ j hjt).2⟩
    · have h := hA.2.2 j (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (h.mono_mem y₅low).mono (by omega)
    · have h := hKB.2.2 j (by simpa using hjt)
      simp only [List.getElem_map, List.getElem_range] at h
      exact (h.mono_mem y₅low).mono (by omega)
  have hT₆ : ∀ I ∈ Is, I.length ≤ t := fun I hI => by
    simpa using objSet_length_le_of_mem_ordClasses hI
  -- the instances of the classes
  wram_exec [hres₅, hfr₅, y₅vu, y₅cl]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  have x₆pcl : x₆.regs lPcl = S₃ := by subst hx₆; wram_simp [y₅cl]
  have x₆pvu : x₆.regs lPvu = F₃ := by subst hx₆; wram_simp [y₅vu]
  have x₆pve : x₆.regs lPve = F₃ + (N + 1) := by subst hx₆; wram_simp [hres₅]
  have x₆fr : x₆.regs lFr = F₃ + (N + 1) + (N + 1) := by subst hx₆; wram_simp [hfr₅]
  have x₆cl : x₆.regs cl = S₃ := by
    rw [show x₆.regs cl = y₅.regs cl by subst hx₆; wram_simp, y₅cl]
  wram_call (ObjSetClassW.exec_rename hw kb (natBank_injective _) x₆ (Is := Is) (e := e)
    (k := k2) (Λ := fun j => Λs.getD j (1, [])) (f := F₃ + (N + 1) + (N + 1)) (T := t)
    (ℓ := ℓ) x₆fr (by rw [x₆pcl, em₆]; exact hcl₆) (by rw [x₆pvu, em₆]; exact hvu₆)
    (by rw [x₆pve, em₆]; exact hve₆) (by rw [em₆]; exact he₆) hT₆ (hfit.of_le (by omega)))
    with y₆ ⟨hlo₆, hhi₆, hlow₆, ⟨vs, hvsl, hch₆, hinst₆⟩, hout₆⟩
  have k₆ : ∀ q : Fin 120, 100 ≤ q.val → y₆.regs q = x₆.regs q :=
    fun q hq => hout₆ q (reg_ne hq (by norm_num))
  obtain ⟨R₆, hR₆⟩ : ∃ v, y₆.regs lRes = v := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs lFr = v := ⟨_, rfl⟩
  rw [hR₆, hF₆] at hch₆
  rw [hF₆] at hinst₆ hlo₆ hhi₆
  have y₆cl : y₆.regs cl = S₃ := by rw [k₆ cl (by decide), x₆cl]
  have y₆low₃ : ∀ a < F₃, y₆.mem a = y₃.mem a := fun a ha => by
    rw [hlow₆ a (by omega), em₆, y₅low₃ a ha]
  have y₆nc : y₆.mem S₃ = vs.length := by
    rw [y₆low₃ S₃ (by have := hcl₃.1; omega), hvsl]
    have := hcl₃.2.1
    simpa using this
  have hIs6 : Is.length * ObjSetClassW.bodyAlloc t ≤ t * ObjSetClassW.bodyAlloc t := hIsA
  -- the array of the instances
  wram_exec [hR₆, hF₆, y₆cl, y₆nc]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
  have x₇pc : x₇.regs vPc = R₆ := by subst hx₇; wram_simp [hR₆]
  have x₇pn : x₇.regs vPn = vs.length := by subst hx₇; wram_simp [y₆cl, y₆nc]
  have x₇fr : x₇.regs vFr = F₆ := by subst hx₇; wram_simp [hF₆]
  wram_call (ObjSetRevW.exec_rename rb (natBank_injective _) x₇ (vs := vs) (f := F₆) x₇fr x₇pn
    (by rw [x₇pc, em₇]; exact hch₆) (hfit.of_le (by unfold ObjSetRevW.alloc; omega)))
    with y₇ ⟨hres₇, hfr₇, hm₇, hent₇, -, -, hlow₇, -, -, -⟩
  have hct : ObjSetClassW.time Is.length t ℓ ≤ ObjSetClassW.time t t ℓ :=
    ObjSetClassW.time_mono hIsl le_rfl le_rfl
  have hrt : ObjSetRevW.time vs.length ≤ ObjSetRevW.time t := by
    unfold ObjSetRevW.time; omega
  have hot : CoSet.OrdClassesW.time ((List.range t).map kf).length ℓ =
      CoSet.OrdClassesW.time t ℓ := by simp
  have htm : time N t ℓ = 2 * ObjSetCopyW.time t + CoSet.OrdClassesW.time t ℓ +
      2 * ObjSetFillW.time N + ObjSetClassW.time t t ℓ + ObjSetRevW.time t + 60 := rfl
  have hral : ObjSetRevW.alloc vs.length = 2 * vs.length + 2 := rfl
  have y₇low : ∀ a < F₆, y₇.mem a = y₆.mem a := fun a ha => by rw [hlow₇ a ha, em₇]
  have y₆low : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
    rw [hlow₆ a (by omega), em₆, y₅low a ha]
  wram_exec [hres₇, hfr₇]
  refine ⟨by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [y₇low a (by omega), y₆low a ha], ?_, ?_, fun i hi => ?_⟩
  · wram_simp
    simp only [List.length_map]
    omega
  · wram_simp
    rw [hm₇, List.length_map, hvsl]
  · wram_simp
    have hi' : i < vs.length := by simp only [List.length_map] at hi; omega
    rw [hent₇ i hi', List.getElem_map]
    have h := hinst₆ i hi'
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    exact (h.mono_mem y₇low).mono (by omega)

end ObjSetTailW

end ShortestVectorLIP.WordRAM.SW19W
