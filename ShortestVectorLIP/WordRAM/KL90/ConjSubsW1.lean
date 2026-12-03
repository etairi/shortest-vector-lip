import ShortestVectorLIP.WordRAM.KL90.SsubW

/-!
# [KL90] stage W5 on the word RAM: the conjugates of a subgroup, Level F and the equivalence test

The second step of the socle-factor procedure enumerates the distinct conjugates of a simple
subnormal subgroup `⟨T⟩` under `⟨S⟩` (`conjSubs O S T`, `Algorithm/KL90/SocleConj.lean`): one new
conjugate per round, the first image `s T' s⁻¹` (`T'` an entry, `s ∈ S`, entries first) whose
generated subgroup is not that of an entry. The entries carry transversal elements that the output
does not use. This file restates the enumeration on generator lists alone, as a loop with a stop flag
and an inner scan, and gives the word-RAM test of the inner scan. No result of the paper is proved
here.

## Level F

* `cImgs S L`: the images `conjL s e`, `e ∈ L` (major), `s ∈ S` (minor); `getElem_cImgs`: the
  entry `q` is `conjL S[q % |S|] L[q / |S|]`.
* `cNew O S L`: the first image not `eqB`-equivalent to an entry; `cLoop O S k L`: `k` rounds.
* `map_conjNew`, `map_conjLoop`, **`conjSubs_eq_cLoop`**: `conjSubs O S T = cLoop O S (n²) [T]`.
* `cLoop_eq_stopIter`: the rounds as iterations with a stop flag; `length_stopIter_cLoop_le` (at most
  `j + 1` entries after `j` rounds), `length_of_mem_stopIter_cLoop` (entries have `|T|` generators).
* `scan_any_take_succ`, `scan_find?_take_succ`: one more step of a scan.

## The program `AnyEqW C` (`16 + (C.r + 16)` registers: `py 0, pA 1, beta 3, half 4,
frontier 5, flag 6, …`; `SubBW` in the bank at `16`)

From a list `Y` (`PermListAt`) and a list of lists `L` (`PermListListAt`), the flag of
`L.any (eqB O Y)` (two `SubBW` per entry). Nothing is allocated.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section ConjLevelF

variable (O : MembershipOracle) {n : ℕ}

/-- The images `conjL s e` of the entries `e` of `L` (major) under the generators `s` (minor). -/
def cImgs (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n)))) :
    List (List (Equiv.Perm (Fin n))) :=
  L.flatMap fun e => S.map fun s => conjL s e

/-- An image is new when its generated subgroup is not that of an entry. -/
def cNewP (L : List (List (Equiv.Perm (Fin n)))) (y : List (Equiv.Perm (Fin n))) : Bool :=
  !(L.any fun e => eqB O y e)

/-- The first new image. -/
def cNew (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n)))) :
    Option (List (Equiv.Perm (Fin n))) :=
  (cImgs S L).find? (cNewP O L)

/-- **The enumeration on generator lists**: add the first new image per round. -/
def cLoop (S : List (Equiv.Perm (Fin n))) :
    ℕ → List (List (Equiv.Perm (Fin n))) → List (List (Equiv.Perm (Fin n)))
  | 0, L => L
  | k + 1, L =>
    match cNew O S L with
    | none => L
    | some y => cLoop S k (L ++ [y])

theorem cLoop_succ_of_none {S : List (Equiv.Perm (Fin n))} {L : List (List (Equiv.Perm (Fin n)))}
    {k : ℕ} (h : cNew O S L = none) : cLoop O S (k + 1) L = L := by
  simp only [cLoop, h]

theorem cLoop_succ_of_some {S : List (Equiv.Perm (Fin n))} {L : List (List (Equiv.Perm (Fin n)))}
    {k : ℕ} {y : List (Equiv.Perm (Fin n))} (h : cNew O S L = some y) :
    cLoop O S (k + 1) L = cLoop O S k (L ++ [y]) := by
  simp only [cLoop, h]

/-- The images of the enumeration of `SocleConj.lean` are those of `cImgs`. -/
theorem map_orbitImages_conj (S : List (Equiv.Perm (Fin n)))
    (L : List (ConjGens n × Equiv.Perm (Fin n))) :
    (orbitImages S L).map (fun e => e.1.toList) = cImgs S (L.map fun e => e.1.toList) := by
  simp only [orbitImages, cImgs, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

/-- The new image of `SocleConj.lean` is that of `cNew`. -/
theorem map_conjNew (S : List (Equiv.Perm (Fin n))) (L : List (ConjGens n × Equiv.Perm (Fin n))) :
    (conjNew O S L).map (fun e => e.1.toList) = cNew O S (L.map fun e => e.1.toList) := by
  unfold conjNew cNew
  rw [← map_orbitImages_conj, List.find?_map]
  congr 2
  funext y
  simp only [Function.comp_def, cNewP, List.any_map, conjRel]

/-- **The enumeration of `SocleConj.lean`** forgets to `cLoop`. -/
theorem map_conjLoop (S : List (Equiv.Perm (Fin n))) :
    ∀ (k : ℕ) (L : List (ConjGens n × Equiv.Perm (Fin n))),
      (conjLoop O S k L).map (fun e => e.1.toList) = cLoop O S k (L.map fun e => e.1.toList)
  | 0, _ => rfl
  | k + 1, L => by
    have e := map_conjNew O S L
    cases h : conjNew O S L with
    | none =>
      rw [h, Option.map_none] at e
      rw [conjLoop_succ_of_none h, cLoop_succ_of_none O e.symm]
    | some y =>
      rw [h, Option.map_some] at e
      rw [conjLoop_succ_of_some h, cLoop_succ_of_some O e.symm, map_conjLoop S k,
        List.map_append, List.map_singleton]

/-- **The conjugates of `⟨T⟩`**: `n²` rounds of `cLoop` from `[T]`. -/
theorem conjSubs_eq_cLoop (S T : List (Equiv.Perm (Fin n))) :
    conjSubs O S T = cLoop O S (n * n) [T] := by
  unfold conjSubs
  rw [map_conjLoop]
  rfl

/-- The stop test of a round: there is no new image. -/
def cP (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n)))) : Bool :=
  (cNew O S L).isNone

/-- One round: append the new image. -/
def cG (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n)))) :
    List (List (Equiv.Perm (Fin n))) :=
  match cNew O S L with
  | none => L
  | some y => L ++ [y]

/-- **The rounds** as iterations with a stop flag. -/
theorem cLoop_eq_stopIter (S : List (Equiv.Perm (Fin n))) (k : ℕ)
    (L : List (List (Equiv.Perm (Fin n)))) :
    cLoop O S k L = (stopIter (cP O S) (cG O S) L k).2 :=
  loop_eq_stopIter (cP O S) (cG O S) (cLoop O S) (fun _ => rfl)
    (fun k a => by
      unfold cP cG
      cases h : cNew O S a with
      | none => rw [cLoop_succ_of_none O h]; rfl
      | some y => rw [cLoop_succ_of_some O h]; rfl) L k

/-- Images have as many generators as the entries. -/
theorem length_of_mem_cImgs {S : List (Equiv.Perm (Fin n))} {L : List (List (Equiv.Perm (Fin n)))}
    {a : ℕ} (hL : ∀ e ∈ L, e.length = a) {y : List (Equiv.Perm (Fin n))} (hy : y ∈ cImgs S L) :
    y.length = a := by
  simp only [cImgs, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨e, he, s, -, rfl⟩ := hy
  rw [length_conjL]
  exact hL e he

/-- **Entries keep their length** along the rounds. -/
theorem length_of_mem_stopIter_cLoop (S : List (Equiv.Perm (Fin n)))
    (L : List (List (Equiv.Perm (Fin n)))) {a : ℕ} (hL : ∀ e ∈ L, e.length = a) (j : ℕ) :
    ∀ e ∈ (stopIter (cP O S) (cG O S) L j).2, e.length = a :=
  stopIter_induction (cP O S) (cG O S) L (fun L' => ∀ e ∈ L', e.length = a) hL
    (fun L' h => by
      unfold cG
      cases hn : cNew O S L' with
      | none => exact h
      | some y =>
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton] at he
          subst he
          exact length_of_mem_cImgs h (List.mem_of_find?_eq_some hn)) j

/-- One round adds at most one entry. -/
theorem length_cG_le (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n)))) :
    (cG O S L).length ≤ L.length + 1 := by
  unfold cG
  cases cNew O S L with
  | none => exact Nat.le_succ _
  | some y => rw [List.length_append, List.length_singleton]

/-- **At most `j + |L|` entries** after `j` rounds. -/
theorem length_stopIter_cLoop_le (S : List (Equiv.Perm (Fin n)))
    (L : List (List (Equiv.Perm (Fin n)))) : ∀ j : ℕ,
    (stopIter (cP O S) (cG O S) L j).2.length ≤ L.length + j
  | 0 => le_refl _
  | j + 1 => by
    have ih := length_stopIter_cLoop_le S L j
    by_cases h1 : (stopIter (cP O S) (cG O S) L j).1 = true
    · rw [stopIter_succ_of_stopped h1]; omega
    · have h1' : (stopIter (cP O S) (cG O S) L j).1 = false := by simpa using h1
      by_cases h2 : cP O S (stopIter (cP O S) (cG O S) L j).2 = true
      · rw [stopIter_succ_of_test h1' h2]
        show (stopIter (cP O S) (cG O S) L j).2.length ≤ _
        omega
      · have h2' : cP O S (stopIter (cP O S) (cG O S) L j).2 = false := by simpa using h2
        rw [stopIter_succ_of_not_test h1' h2']
        show (cG O S (stopIter (cP O S) (cG O S) L j).2).length ≤ _
        have := length_cG_le O S (stopIter (cP O S) (cG O S) L j).2
        omega

/-- The entry `q` of the images. -/
theorem getElem_cImgs (S : List (Equiv.Perm (Fin n))) :
    ∀ (L : List (List (Equiv.Perm (Fin n)))) (q : ℕ) (hq : q < (cImgs S L).length),
      ∃ (hi : q / S.length < L.length) (hj : q % S.length < S.length),
        (cImgs S L)[q] = conjL S[q % S.length] L[q / S.length]
  | [], q, hq => by simp [cImgs] at hq
  | e :: L, q, hq => by
    have hc : cImgs S (e :: L) = S.map (fun s => conjL s e) ++ cImgs S L := by
      simp [cImgs]
    have hlen : (cImgs S (e :: L)).length = S.length + (cImgs S L).length := by
      rw [hc, List.length_append, List.length_map]
    have hS : 0 < S.length := by
      rcases Nat.eq_zero_or_pos S.length with h | h
      · exfalso
        have : (cImgs S (e :: L)).length = 0 := by
          simp [cImgs, List.length_eq_zero_iff.1 h]
        omega
      · exact h
    by_cases hqS : q < S.length
    · refine ⟨by rw [Nat.div_eq_of_lt hqS]; simp, by rw [Nat.mod_eq_of_lt hqS]; exact hqS, ?_⟩
      simp only [hc]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hqS), List.getElem_map]
      simp only [Nat.div_eq_of_lt hqS, Nat.mod_eq_of_lt hqS, List.getElem_cons_zero]
    · have hq' : q - S.length < (cImgs S L).length := by omega
      obtain ⟨hi, hj, he⟩ := getElem_cImgs S L (q - S.length) hq'
      have hdiv : q / S.length = (q - S.length) / S.length + 1 :=
        Nat.div_eq_sub_div hS (by omega)
      have hmod : q % S.length = (q - S.length) % S.length :=
        Nat.mod_eq_sub_mod (by omega)
      refine ⟨by rw [hdiv]; simp; omega, by rw [hmod]; exact hj, ?_⟩
      simp only [hc]
      rw [List.getElem_append_right (by rw [List.length_map]; omega)]
      simp only [List.length_map]
      rw [he]
      congr 1
      · simp only [hmod]
      · simp only [hdiv, List.getElem_cons_succ]

/-- The length of the images. -/
theorem length_cImgs (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n)))) :
    (cImgs S L).length = L.length * S.length := by
  unfold cImgs
  rw [List.length_flatMap]
  simp [List.sum_replicate, Nat.mul_comm]

end ConjLevelF

section ScanLevelF

variable {α : Type*}

/-- One more entry of an `any` scan. -/
theorem scan_any_take_succ (p : α → Bool) (l : List α) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).any p = ((l.take k).any p || p l[k]) := by
  rw [List.take_add_one, List.any_append, List.getElem?_eq_getElem hk]
  simp

/-- One more entry of a `find?` scan. -/
theorem scan_find?_take_succ (p : α → Bool) (l : List α) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).find? p =
      match (l.take k).find? p with
      | some y => some y
      | none => if p l[k] then some l[k] else none := by
  rw [List.take_add_one, List.find?_append, List.getElem?_eq_getElem hk]
  cases (l.take k).find? p with
  | some y => rfl
  | none =>
    simp only [Option.none_or, Option.toList_some]
    by_cases h : p l[k] = true
    · rw [ite_eq_left h]; simp [h]
    · rw [ite_eq_right h]; simp [h]

end ScanLevelF

/-! ### The equivalence test `AnyEqW` -/

namespace AnyEqW

variable {O : MembershipOracle}

/-- The bank of `SubBW`: register `j` is register `16 + j`. -/
def sb (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (16 + (C.r + 16)) := ⟨16 + j.val, by omega⟩

theorem sb_injective (C : MembershipCode O) : (sb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)
theorem sb_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (16 + (C.r + 16)))
    (hi : i.val < 16) : sb C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the list `Y` (kept). -/
abbrev py : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the list of lists `L` (kept). -/
abbrev pA : Fin (16 + M) := ⟨1, by omega⟩
/-- The length of `L`. -/
abbrev ln : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (16 + M) := ⟨4, by omega⟩
/-- The frontier (kept: nothing is allocated). -/
abbrev frontier : Fin (16 + M) := ⟨5, by omega⟩
/-- Output: `1` iff some entry generates the same subgroup as `Y`. -/
abbrev flag : Fin (16 + M) := ⟨6, by omega⟩
/-- Loop index. -/
abbrev tt : Fin (16 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨8, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + M) := ⟨9, by omega⟩
/-- The current entry. -/
abbrev pe : Fin (16 + M) := ⟨10, by omega⟩
/-- The first inclusion flag, then the sum. -/
abbrev f1 : Fin (16 + M) := ⟨11, by omega⟩
/-- The second inclusion flag. -/
abbrev f2 : Fin (16 + M) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + M) := ⟨13, by omega⟩
/-- Constant two. -/
abbrev two : Fin (16 + M) := ⟨14, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `SubBW.pS`. -/
abbrev sS : Fin (16 + (C.r + 16)) := sb C SubBW.pS
/-- Bank register `SubBW.pT`. -/
abbrev sT : Fin (16 + (C.r + 16)) := sb C SubBW.pT
/-- Bank register `SubBW.beta`. -/
abbrev sBeta : Fin (16 + (C.r + 16)) := sb C SubBW.beta
/-- Bank register `SubBW.half`. -/
abbrev sHalf : Fin (16 + (C.r + 16)) := sb C SubBW.half
/-- Bank register `SubBW.frontier`. -/
abbrev sFr : Fin (16 + (C.r + 16)) := sb C SubBW.frontier
/-- Bank register `SubBW.flag`. -/
abbrev sFlag : Fin (16 + (C.r + 16)) := sb C SubBW.flag

end BRegs

variable (C : MembershipCode O)

/-- One entry: both inclusion tests; set the flag if both hold. -/
def body : Code .standard (16 + (C.r + 16)) := ram[
  pe ← pA + one; pe ← pe + tt; pe ← *pe;
  sS ← py; sT ← pe; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SubBW.program C).rename (sb C)⟫; f1 ← sFlag;
  sS ← pe; sT ← py; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SubBW.program C).rename (sb C)⟫; f2 ← sFlag;
  f1 ← f1 + f2; if f1 = two then [ flag ← one ] else [ t ← t ];
  tt ← tt + one ]

/-- All entries. -/
def loop : Code .standard (16 + (C.r + 16)) := .loop (.lt tt ln) (body C)

/-- **The equivalence test** `L.any (eqB O Y)`. -/
def program : Code .standard (16 + (C.r + 16)) := ram[
  one ← #1; zero ← #0; two ← #2; flag ← #0; tt ← #0; ln ← *pA; ⟪loop C⟫ ]

/-- The instruction bound of one entry, for degree `N` and lists of at most `a` generators. -/
def bodyTime (N a : ℕ) : ℕ := 2 * SubBW.time C N a a + 40

/-- **The instruction bound** for degree `N`, `l` entries and lists of at most `a` generators. -/
def time (N l a : ℕ) : ℕ := l * (bodyTime C N a + 2) + 10

theorem time_mono {N N' l l' a a' : ℕ} (hN : N ≤ N') (hl : l ≤ l') (ha : a ≤ a') :
    time C N l a ≤ time C N' l' a' := by
  unfold time bodyTime
  have h1 := SubBW.time_mono C hN ha ha
  have h2 := Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 h1) 40) 2)
  omega

/-- The loop invariant after `k` entries. -/
def Inv (x : Data (16 + (C.r + 16))) {N : ℕ} (Y : List (Equiv.Perm (Fin N)))
    (L : List (List (Equiv.Perm (Fin N)))) (f : ℕ) (k : ℕ) (y : Data (16 + (C.r + 16))) : Prop :=
  (∀ q : Fin (16 + (C.r + 16)), q.val < 6 → q ≠ ln → y.regs q = x.regs q) ∧
    y.regs ln = L.length ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧
    y.regs flag = (if (L.take k).any (eqB O Y) = true then 1 else 0) ∧
    ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 8000000 in
/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + (C.r + 16))) {N f A : ℕ}
    {Y : List (Equiv.Perm (Fin N))} {L : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hY : PermListAt w x.mem (x.regs py) Y f) (hL : PermListListAt w x.mem (x.regs pA) L f)
    (hYA : Y.length ≤ A) (hLA : ∀ e ∈ L, e.length ≤ A)
    (hfit : Fits w (f + citedPolyBound C.c (N + A))) (y : Data (16 + (C.r + 16)))
    (hy : Inv C x Y L f (y.regs tt) y) (hlt : y.regs tt < L.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C N A) ∧ Inv C x Y L f (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs tt = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, hln, h1, h0, h2, hfl, hmem⟩ := hy
  have ypy : y.regs py = x.regs py := hkeep py (by simp) (by simp)
  have ypA : y.regs pA = x.regs pA := hkeep pA (by simp) (by simp)
  have ybeta : y.regs beta = radix w := (hkeep beta (by simp) (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hkeep half (by simp) (by simp)).trans hhalf
  have yfr : y.regs frontier = f := (hkeep frontier (by simp) (by simp)).trans hf
  have hYy : PermListAt w y.mem (x.regs py) Y f := hY.mono_mem hmem
  have hLy : PermListListAt w y.mem (x.regs pA) L f := hL.mono_mem hmem
  have he : PermListAt w y.mem (y.mem (x.regs pA + 1 + k)) L[k] f := hLy.2.2 k hlt
  have hpA1 : x.regs pA + 1 + k < f := by have := hLy.1; omega
  have hek : L[k].length ≤ A := hLA _ (List.getElem_mem hlt)
  have hT1 := SubBW.time_mono C (le_refl N) hYA hek
  have hT2 := SubBW.time_mono C (le_refl N) hek hYA
  have fA : Fits w (x.regs pA + 1 + k) := hfit.of_le (by omega)
  have hsi := sb_injective C
  have b1 : sS (C := C) ≠ sT := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b2 : sS (C := C) ≠ sBeta := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b3 : sS (C := C) ≠ sHalf := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b4 : sS (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b5 : sT (C := C) ≠ sBeta := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b6 : sT (C := C) ≠ sHalf := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b7 : sT (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b8 : sBeta (C := C) ≠ sHalf := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b9 : sBeta (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have b10 : sHalf (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
  have hc1 := membership_citedPolyBound_le C.c (show N + L[k].length ≤ N + A by omega)
  have hc2 := membership_citedPolyBound_le C.c (show N + Y.length ≤ N + A by omega)
  have o1 : ∀ j, sb C j ≠ py := fun j => sb_ne C j py (by simp)
  have o2 : ∀ j, sb C j ≠ pe := fun j => sb_ne C j pe (by simp)
  have o3 : ∀ j, sb C j ≠ beta := fun j => sb_ne C j beta (by simp)
  have o4 : ∀ j, sb C j ≠ half := fun j => sb_ne C j half (by simp)
  have o5 : ∀ j, sb C j ≠ frontier := fun j => sb_ne C j frontier (by simp)
  unfold body
  wram_exec [ypA, h1]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hpe₁ : y₁.regs pe = y.mem (x.regs pA + 1 + k) := by subst hy₁; wram_simp [ypA, h1, hk]
  obtain ⟨y₂, hy₂, hfl₂, hmem₂, -, -, -, -, -, hfr₂⟩ :=
    SubBW.exec_rename C (sb C) hsi hw y₁ (S := Y) (T := L[k]) (f := f)
      (by show y₁.regs sFr = f; subst hy₁; wram_simp [yfr])
      (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [ybeta])
      (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [yhalf])
      (by show PermListAt w y₁.mem (y₁.regs sS) Y f; rw [em₁]; subst hy₁; wram_simp [ypy]
          exact hYy)
      (by show PermListAt w y₁.mem (y₁.regs sT) L[k] f; rw [em₁]; subst hy₁
          wram_simp [ypA, h1, hk]
          exact he)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have r₂ : ∀ q : Fin (16 + (C.r + 16)), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hfr₂ q fun j => sb_ne C j q hq
  have em₂ : ∀ a < f, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have v1 : ∀ q : Fin (16 + (C.r + 16)), q.val < 16 → q ≠ pe → y₂.regs q = y.regs q := by
    intro q hq e
    rw [r₂ q hq]
    have e1 : ∀ j, sb C j ≠ q := fun j => sb_ne C j q hq
    subst hy₁; wram_simp
  wram_exec [hfl₂, hpe₁, r₂ pe (by simp), v1 py (by simp) (by simp), ypy,
    v1 beta (by simp) (by simp), ybeta, v1 half (by simp) (by simp), yhalf,
    v1 frontier (by simp) (by simp), yfr]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hfl₄, hmem₄, -, -, -, -, -, hfr₄⟩ :=
    SubBW.exec_rename C (sb C) hsi hw y₃ (S := L[k]) (T := Y) (f := f)
      (by show y₃.regs sFr = f; subst hy₃; wram_simp [v1 frontier (by simp) (by simp), yfr])
      (by show y₃.regs sBeta = radix w; subst hy₃; wram_simp [v1 beta (by simp) (by simp), ybeta])
      (by show y₃.regs sHalf = w / 2; subst hy₃; wram_simp [v1 half (by simp) (by simp), yhalf])
      (by show PermListAt w y₃.mem (y₃.regs sS) L[k] f; rw [em₃]; subst hy₃
          wram_simp [r₂ pe (by simp), hpe₁]
          exact he.mono_mem em₂)
      (by show PermListAt w y₃.mem (y₃.regs sT) Y f; rw [em₃]; subst hy₃
          wram_simp [v1 py (by simp) (by simp), ypy]
          exact hYy.mono_mem em₂)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have r₄ : ∀ q : Fin (16 + (C.r + 16)), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hfr₄ q fun j => sb_ne C j q hq
  have v3 : ∀ q : Fin (16 + (C.r + 16)), q.val < 16 → q ≠ pe → q ≠ f1 → y₄.regs q = y.regs q := by
    intro q hq e e'
    rw [r₄ q hq]
    have e1 : ∀ j, sb C j ≠ q := fun j => sb_ne C j q hq
    rw [← v1 q hq e]
    subst hy₃; wram_simp
  have hf1 : y₄.regs f1 = (if subB O Y L[k] = true then 1 else 0) := by
    rw [r₄ f1 (by simp)]; subst hy₃; wram_simp
  have htwo := (v3 two (by simp) (by simp) (by simp)).trans h2
  have hone := (v3 one (by simp) (by simp) (by simp)).trans h1
  have htt := (v3 tt (by simp) (by simp) (by simp)).trans hk
  have hnext : (L.take (k + 1)).any (eqB O Y) =
      ((L.take k).any (eqB O Y) || (subB O Y L[k] && subB O L[k] Y)) :=
    scan_any_take_succ _ L k hlt
  have hfin : ∀ q : Fin (16 + (C.r + 16)), q.val < 6 → q ≠ ln → y₄.regs q = x.regs q := by
    intro q hq hq'
    rw [v3 q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 11; omega))]
    exact hkeep q hq hq'
  have hm4 : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a ha, em₃, em₂ a ha, hmem a ha]
  obtain ⟨va, hva⟩ : ∃ v, (if subB O Y L[k] = true then 1 else 0) = v := ⟨_, rfl⟩
  obtain ⟨vb, hvb⟩ : ∃ v, (if subB O L[k] Y = true then 1 else 0) = v := ⟨_, rfl⟩
  have hva1 : va ≤ 1 := by rw [← hva]; split <;> omega
  have hvb1 : vb ≤ 1 := by rw [← hvb]; split <;> omega
  have hsum : va + vb = 2 ↔ (subB O Y L[k] && subB O L[k] Y) = true := by
    rw [← hva, ← hvb]
    cases subB O Y L[k] <;> cases subB O L[k] Y <;> simp
  rw [hva] at hf1
  rw [hvb] at hfl₄
  have f3 : Fits w (va + vb) := hfit.of_le (by omega)
  have hBT : bodyTime C N A = 2 * SubBW.time C N A A + 40 := rfl
  wram_exec [hfl₄, hf1, htwo, hone, htt]
  · -- both inclusions: the flag is set
    have hp : (subB O Y L[k] && subB O L[k] Y) = true := hsum.1 hc
    refine ⟨⟨fun q hq hq' => ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · have n1 : q ≠ f2 := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have n2 : q ≠ f1 := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n3 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      have n4 : q ≠ tt := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      wram_simp; exact hfin q hq hq'
    · wram_simp; rw [v3 ln (by simp) (by simp) (by simp), hln]
    · wram_simp; exact hone
    · wram_simp; rw [v3 zero (by simp) (by simp) (by simp), h0]
    · wram_simp; exact htwo
    · wram_simp; rw [hnext, hp, Bool.or_true]; rfl
    · wram_simp; exact hm4 a ha
  · -- otherwise: unchanged
    have hp : (subB O Y L[k] && subB O L[k] Y) = false := by
      rcases h : (subB O Y L[k] && subB O L[k] Y)
      · rfl
      · exact absurd (hsum.2 h) hc
    refine ⟨⟨fun q hq hq' => ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · have n1 : q ≠ f2 := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have n2 : q ≠ f1 := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n3 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
      have n4 : q ≠ tt := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      wram_simp; exact hfin q hq hq'
    · wram_simp; rw [v3 ln (by simp) (by simp) (by simp), hln]
    · wram_simp; exact hone
    · wram_simp; rw [v3 zero (by simp) (by simp) (by simp), h0]
    · wram_simp; exact htwo
    · wram_simp; rw [hnext, hp, Bool.or_false, v3 flag (by simp) (by simp) (by simp), hfl]
    · wram_simp; exact hm4 a ha

set_option maxHeartbeats 4000000 in
/-- **The equivalence test.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, a list `Y`
(`PermListAt`) at `py` and a list of lists `L` (`PermListListAt`) at `pA` below the frontier `f`,
all with at most `A` generators, and `f + citedPolyBound C.c (N + A)` fitting a word, the program
leaves in `flag` the flag of `L.any (eqB O Y)` within `time C N |L| A` instructions. It allocates
nothing: memory below `f` and the registers `py, pA, beta, half, frontier` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + (C.r + 16))) {N f A : ℕ}
    {Y : List (Equiv.Perm (Fin N))} {L : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hY : PermListAt w x.mem (x.regs py) Y f) (hL : PermListListAt w x.mem (x.regs pA) L f)
    (hYA : Y.length ≤ A) (hLA : ∀ e ∈ L, e.length ≤ A)
    (hfit : Fits w (f + citedPolyBound C.c (N + A))) :
    ∃ y, ExecWithin w (program C) x y (time C N L.length A) ∧
      y.regs flag = (if L.any (eqB O Y) = true then 1 else 0) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs py = x.regs py ∧ y.regs pA = x.regs pA ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half ∧ y.regs frontier = x.regs frontier := by
  have hpA : x.regs pA < f := by have := hL.1; omega
  have fA : Fits w (x.regs pA) := hfit.of_le (by omega)
  have hlen : x.mem (x.regs pA) = L.length := hL.2.1
  have f2 : Fits w 2 := by
    unfold Fits
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  unfold program time
  wram_exec [hlen]
  refine WP.name fun y hy => ?_
  have hyc : y.regs tt = 0 := by subst hy; wram_simp
  have hI₀ : Inv C x Y L f (y.regs tt) y := by
    rw [hyc]
    subst hy
    refine ⟨fun q hq hq' => ?_, by wram_simp [hlen], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; simp, fun a _ => by wram_simp⟩
    have n1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have n2 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have n3 : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
    have n4 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have n5 : q ≠ tt := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    wram_simp
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := tt) (limit := ln) (body := body C)
    (Inv C x Y L f) (fun y hy => hy.2.1)
    (fun y hy hlt => body_step C hw x hf hbeta hhalf hY hL hYA hLA hfit y hy hlt) (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  obtain ⟨hk, -, -, -, -, hfl, hm⟩ := hIz
  rw [List.take_of_length_le (le_refl _)] at hfl
  refine WP.of_execWithin hz ?_
  exact ⟨by omega, hfl, hm, hk py (by simp) (by simp), hk pA (by simp) (by simp),
    hk beta (by simp) (by simp), hk half (by simp) (by simp), hk frontier (by simp) (by simp)⟩

/-- `AnyEqW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin (16 + (C.r + 16)) → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {N f A : ℕ} {Y : List (Equiv.Perm (Fin N))}
    {L : List (List (Equiv.Perm (Fin N)))} (hf : x.regs (g frontier) = f)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hY : PermListAt w x.mem (x.regs (g py)) Y f)
    (hL : PermListListAt w x.mem (x.regs (g pA)) L f) (hYA : Y.length ≤ A)
    (hLA : ∀ e ∈ L, e.length ≤ A) (hfit : Fits w (f + citedPolyBound C.c (N + A))) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N L.length A) ∧
      y.regs (g flag) = (if L.any (eqB O Y) = true then 1 else 0) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g py) = x.regs (g py) ∧
      y.regs (g pA) = x.regs (g pA) ∧ y.regs (g beta) = x.regs (g beta) ∧
      y.regs (g half) = x.regs (g half) ∧ y.regs (g frontier) = x.regs (g frontier) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hbeta hhalf hY hL hYA hLA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end AnyEqW

end ShortestVectorLIP.WordRAM.KL90W
