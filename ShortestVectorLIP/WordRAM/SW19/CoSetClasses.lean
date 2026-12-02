import ShortestVectorLIP.WordRAM.SW19.CoSet
import ShortestVectorLIP.WordRAM.SW19.KeysW2

/-!
# [SW19] on the word RAM: classes of entries by word-list keys, part 1 (M9, W5)

The ordered partitions `ordClasses` and the bundles `bundles` of `Algorithm/SW19/Classes.lean`
(stage F3) partition a list of entries by keys. On the word RAM the entries are pairs of words
(pointers, for instance the two cosets of an entry of a CL_Set list, or a coset and a set of
vertices of a hyperedge) and the keys are word lists (serializations, or the flags of a set of
vertices). This file fixes the layouts and writes the class of one key; `CoSetClasses2.lean`
writes all classes. It proves no numbered statement of [SW19] or of the paper. Shared by CL_Set
(W5) and CL_Hyper (W4).

## Layouts

* `CoSet.PairListAt w m q l f`: a list `l` of word pairs: the length at `q`, then `l[k].1` at
  `q + 1 + 2k` and `l[k].2` at `q + 2 + 2k` (the cells of `SetListAt` and `HyperListAt`);
* `CoSet.PairListListAt w m q L f`: a list of such lists: the length at `q`, a pointer to `L[k]` at
  `q + 1 + k`;
* `CoSet.vflags A`: the flags of a set of vertices; `vsetAt_iff_wordListAt`: a `VSetAt` **is** the
  word list of its flags (same cells), and `vflags_injective`, so sets of vertices are keys as they
  are stored.

## Level F

* `CoSet.classOf es ks k`: the entries of `es` whose key (in `ks`, parallel) is `k`.
* `ordClasses_zip_eq`, `bundles_zip_eq`: the ordered partition and the bundles of the entries are
  `classOf` of the sorted distinct keys and of the deduplicated keys.

## `CoSet.BlockW` (40 registers; `LexCmpW` in the bank `0, …, 15`)

Interface `pe 16` (entries, `PairListAt`), `pk 17` (keys, `WordListListAt`), `pkey 18` (the key `k`,
`WordListAt`), `frontier 19`, `res 20`. Two scans of the keys, one comparison each (`LexCmpW`,
code `1`): the number of entries of key `k`, written at the frontier, then their pairs after it.
The block `classOf es ks k` ends exactly at `f + 1 + 2 |classOf es ks k|`.
`time n ℓ = n (LexCmpW.time ℓ + 12) + n (LexCmpW.time ℓ + 22) + 20` for `n` entries and keys of
length at most `ℓ`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

namespace CoSet

/-! ### Layouts -/

section Layouts

/-- **A list of word pairs** at `q`: the length at `q`, then the first word of entry `k` at
`q + 1 + 2k` and the second at `q + 2 + 2k`, all below `f`. -/
def PairListAt (_w : ℕ) (m : ℕ → ℕ) (q : ℕ) (l : List (ℕ × ℕ)) (f : ℕ) : Prop :=
  q + 1 + 2 * l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), m (q + 1 + 2 * k) = l[k].1 ∧ m (q + 2 + 2 * k) = l[k].2

/-- **A list of lists of word pairs** at `q`: the length at `q`, then a pointer to the list `L[k]`
(`PairListAt`) at `q + 1 + k`. -/
def PairListListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (L : List (List (ℕ × ℕ))) (f : ℕ) : Prop :=
  q + 1 + L.length ≤ f ∧ m q = L.length ∧ ∀ k (hk : k < L.length), PairListAt w m (m (q + 1 + k)) L[k] f

variable {w : ℕ} {m m' : ℕ → ℕ}

/-- **Frame.** A list of word pairs below `f` stays valid when memory below `f` is unchanged. -/
theorem PairListAt.mono_mem {q f : ℕ} {l : List (ℕ × ℕ)} (h : PairListAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : PairListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + 2 * k) (by omega), hm (q + 2 + 2 * k) (by omega)]
  exact hl k hk

/-- Raising the bound keeps a list of word pairs valid. -/
theorem PairListAt.mono {q f f' : ℕ} {l : List (ℕ × ℕ)} (h : PairListAt w m q l f) (hf : f ≤ f') :
    PairListAt w m q l f' :=
  ⟨h.1.trans hf, h.2⟩

/-- **The representation determines the list of word pairs.** -/
theorem PairListAt.unique {q f f' : ℕ} {l l' : List (ℕ × ℕ)} (h : PairListAt w m q l f)
    (h' : PairListAt w m q l' f') : l = l' := by
  have hlen : l.length = l'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem hlen fun k hk hk' =>
    Prod.ext ((h.2.2 k hk).1.symm.trans (h'.2.2 k hk').1)
      ((h.2.2 k hk).2.symm.trans (h'.2.2 k hk').2)

/-- **Frame.** A list of lists of word pairs below `f` stays valid when memory below `f` is
unchanged. -/
theorem PairListListAt.mono_mem {q f : ℕ} {L : List (List (ℕ × ℕ))} (h : PairListListAt w m q L f)
    (hm : ∀ a < f, m' a = m a) : PairListListAt w m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hL k hk).mono_mem hm

/-- Raising the bound keeps a list of lists of word pairs valid. -/
theorem PairListListAt.mono {q f f' : ℕ} {L : List (List (ℕ × ℕ))} (h : PairListListAt w m q L f)
    (hf : f ≤ f') : PairListListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **The representation determines the list of lists of word pairs.** -/
theorem PairListListAt.unique {q f f' : ℕ} {L L' : List (List (ℕ × ℕ))}
    (h : PairListListAt w m q L f) (h' : PairListListAt w m q L' f') : L = L' := by
  have hlen : L.length = L'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem hlen fun k hk hk' => (h.2.2 k hk).unique (h'.2.2 k hk')

/-- The flags of a set of vertices, in the order of the vertices. -/
def vflags {N : ℕ} (A : Finset (Fin N)) : List ℕ :=
  (List.finRange N).map fun i => if i ∈ A then 1 else 0

/-- There is one flag per vertex. -/
@[simp]
theorem length_vflags {N : ℕ} (A : Finset (Fin N)) : (vflags A).length = N := by
  simp [vflags]

/-- **Sets of vertices are determined by their flags.** -/
theorem vflags_injective {N : ℕ} : Function.Injective (vflags (N := N)) := by
  intro A B h
  ext i
  have e := List.map_inj_left.1 h i (List.mem_finRange i)
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all

/-- **A stored set of vertices is the word list of its flags** (the same cells). -/
theorem vsetAt_iff_wordListAt {N p f : ℕ} {A : Finset (Fin N)} :
    VSetAt w m p A f ↔ WordListAt w m p (vflags A) f := by
  constructor
  · rintro ⟨hp, hN, hA⟩
    refine ⟨by rw [length_vflags]; omega, by rw [length_vflags, hN], fun i hi => ?_⟩
    rw [length_vflags] at hi
    rw [hA ⟨i, hi⟩]
    simp [vflags]
  · rintro ⟨hp, hN, hA⟩
    rw [length_vflags] at hp hN
    refine ⟨by omega, hN, fun i => ?_⟩
    rw [hA i.val (by rw [length_vflags]; exact i.2)]
    simp [vflags]

end Layouts

/-! ### Level F: classes -/

section LevelF

/-- **The class of the key `k`**: the entries of `es` whose key in the parallel list `ks` is `k`. -/
def classOf (es : List (ℕ × ℕ)) (ks : List (List ℕ)) (k : List ℕ) : List (ℕ × ℕ) :=
  ((es.zip ks).filter fun e => decide (e.2 = k)).map Prod.fst

/-- **The ordered partition of the entries** by their keys is the list of the classes of the sorted
distinct keys. -/
theorem ordClasses_zip_eq {es : List (ℕ × ℕ)} {ks : List (List ℕ)} (hlen : es.length = ks.length) :
    (ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst) =
      (Keys.sortDedup ks).map (classOf es ks) := by
  rw [ordClasses, keyList_eq_sortDedup, List.map_snd_zip (by omega), List.map_map]
  rfl

/-- **The bundles of the entries** by their keys are the classes of the deduplicated keys. -/
theorem bundles_zip_eq {es : List (ℕ × ℕ)} {ks : List (List ℕ)} (hlen : es.length = ks.length) :
    (bundles Prod.snd (es.zip ks)).map (List.map Prod.fst) = ks.dedup.map (classOf es ks) := by
  rw [bundles, List.map_snd_zip (by omega), List.map_map]
  rfl

/-- The entries of a zipped list. -/
theorem getElem_zip_of_length {es : List (ℕ × ℕ)} {ks : List (List ℕ)}
    (hlen : es.length = ks.length) {j : ℕ} (hj : j < ks.length) :
    (es.zip ks)[j]'(by rw [List.length_zip]; omega) = (es[j]'(by omega), ks[j]) :=
  List.getElem_zip

/-- One more entry of the scan, kept by the filter. -/
theorem filter_take_succ_of_pos {α : Type*} (p : α → Bool) {l : List α} {j : ℕ} (hj : j < l.length)
    (hp : p l[j] = true) : (l.take (j + 1)).filter p = (l.take j).filter p ++ [l[j]] := by
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_singleton, hp]
  rfl

/-- One more entry of the scan, dropped by the filter. -/
theorem filter_take_succ_of_neg {α : Type*} (p : α → Bool) {l : List α} {j : ℕ} (hj : j < l.length)
    (hp : p l[j] = false) : (l.take (j + 1)).filter p = (l.take j).filter p := by
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_singleton, hp]
  simp

end LevelF

/-! ### `BlockW`: the class of one key -/

namespace BlockW

/-- Bank register: `LexCmpW.pa`. -/
abbrev cPa : Fin 40 := 0
/-- Bank register: `LexCmpW.pb`. -/
abbrev cPb : Fin 40 := 1
/-- Bank register: `LexCmpW.res`. -/
abbrev cRes : Fin 40 := 2
/-- Input: the entries (`PairListAt`; kept). -/
abbrev pe : Fin 40 := 16
/-- Input: the keys (`WordListListAt`; kept). -/
abbrev pk : Fin 40 := 17
/-- Input: the key of the class (`WordListAt`; kept). -/
abbrev pkey : Fin 40 := 18
/-- The frontier. -/
abbrev frontier : Fin 40 := 19
/-- Output: the address of the block. -/
abbrev res : Fin 40 := 20
/-- The number of entries. -/
abbrev n : Fin 40 := 21
/-- The index of the scan. -/
abbrev idx : Fin 40 := 22
/-- The number of entries of the key. -/
abbrev cnt : Fin 40 := 23
/-- The write cursor. -/
abbrev pos : Fin 40 := 24
/-- Address scratch. -/
abbrev addr : Fin 40 := 25
/-- Constant one. -/
abbrev one : Fin 40 := 26
/-- Value scratch. -/
abbrev u : Fin 40 := 27

/-- `LexCmpW` in its bank. -/
def lexCode : Code .standard 40 := LexCmpW.program.rename (natBank (k := 16) (n := 40) (by norm_num))

/-- One entry of the counting scan. -/
def countBody : Code .standard 40 := ram[
  addr ← pk + one; addr ← addr + idx; cPa ← *addr; cPb ← pkey; ⟪lexCode⟫;
  if cRes = one then [ cnt ← cnt + one ] else [ u ← u ];
  idx ← idx + one ]

/-- The counting scan. -/
def countLoop : Code .standard 40 := .loop (.lt idx n) countBody

/-- One entry of the copying scan. -/
def copyBody : Code .standard 40 := ram[
  addr ← pk + one; addr ← addr + idx; cPa ← *addr; cPb ← pkey; ⟪lexCode⟫;
  if cRes = one then [
    addr ← idx + idx; addr ← pe + addr; addr ← addr + one; u ← *addr; *pos ← u;
    pos ← pos + one; addr ← addr + one; u ← *addr; *pos ← u; pos ← pos + one ]
  else [ u ← u ];
  idx ← idx + one ]

/-- The copying scan. -/
def copyLoop : Code .standard 40 := .loop (.lt idx n) copyBody

/-- **The class of the key at `pkey`**: its size at the frontier, then its pairs. -/
def program : Code .standard 40 := ram[
  one ← #1; n ← *pk; cnt ← #0; idx ← #0; ⟪countLoop⟫;
  res ← frontier; *res ← cnt; pos ← res + one; idx ← #0; ⟪copyLoop⟫; frontier ← pos ]

/-- The instruction bound, for `n` entries and keys of length at most `ℓ`. -/
def time (n ℓ : ℕ) : ℕ :=
  n * (LexCmpW.time ℓ + 10 + 2) + 2 + n * (LexCmpW.time ℓ + 20 + 2) + 2 + 16

/-- `time` is monotone. -/
theorem time_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') : time n ℓ ≤ time n' ℓ' := by
  unfold time LexCmpW.time
  have h₁ : n * (22 * ℓ + 26 + 10 + 2) ≤ n' * (22 * ℓ' + 26 + 10 + 2) :=
    Nat.mul_le_mul hn (by omega)
  have h₂ : n * (22 * ℓ + 26 + 20 + 2) ≤ n' * (22 * ℓ' + 26 + 20 + 2) :=
    Nat.mul_le_mul hn (by omega)
  omega

/-- A register of the interface is not in the bank of `LexCmpW`. -/
private theorem reg_ne {q : Fin 40} (hq : 16 ≤ q.val) (k : Fin 16) :
    natBank (k := 16) (n := 40) (by norm_num) k ≠ q :=
  natBank_ne _ hq k

/-- The test of the class of `k`. -/
abbrev keyP (k : List ℕ) : (ℕ × ℕ) × List ℕ → Bool := fun e => decide (e.2 = k)

/-- The invariant of the counting scan after `i` entries. -/
private def CInv (x₀ : Data 40) (Z : List ((ℕ × ℕ) × List ℕ)) (k : List ℕ) (i : ℕ)
    (y : Data 40) : Prop :=
  (∀ q : Fin 40, 16 ≤ q.val → q ≠ idx → q ≠ cnt → q ≠ addr → q ≠ u → y.regs q = x₀.regs q) ∧
    y.mem = x₀.mem ∧ y.regs cnt = ((Z.take i).filter (keyP k)).length

private theorem count_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 40} {es : List (ℕ × ℕ)}
    {ks : List (List ℕ)} {k : List ℕ} {Pk Pkey F ℓ : ℕ} (hpk : x₀.regs pk = Pk)
    (hpkey : x₀.regs pkey = Pkey) (hone : x₀.regs one = 1)
    (hks : WordListListAt w x₀.mem Pk ks F) (hkey : WordListAt w x₀.mem Pkey k F)
    (hlen : es.length = ks.length) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w F)
    (y : Data 40) (hy : CInv x₀ (es.zip ks) k (y.regs idx) y) (hlt : y.regs idx < ks.length) :
    ∃ z, ExecWithin w countBody y z (LexCmpW.time ℓ + 10) ∧
      CInv x₀ (es.zip ks) k (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨hkeep, hmem, hc⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs idx = i := ⟨_, rfl⟩
  rw [hi] at hc hlt ⊢
  have ypk : y.regs pk = Pk := by
    rw [hkeep pk (by decide) (by decide) (by decide) (by decide) (by decide), hpk]
  have ypkey : y.regs pkey = Pkey := by
    rw [hkeep pkey (by decide) (by decide) (by decide) (by decide) (by decide), hpkey]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hKF := hks.1
  have hPi : WordListAt w y.mem (y.mem (Pk + 1 + i)) ks[i] F := by rw [hmem]; exact hks.2.2 i hlt
  obtain ⟨Q, hQ⟩ : ∃ Q, y.mem (Pk + 1 + i) = Q := ⟨_, rfl⟩
  rw [hQ] at hPi
  have hcle : ((((es.zip ks).take i).filter (keyP k)).length) ≤ i :=
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have f1 : Fits w (Pk + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pk + 1 + i) := hfit.of_le (by omega)
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  have f4 : Fits w ((((es.zip ks).take i).filter (keyP k)).length + 1) := hfit.of_le (by omega)
  have htl : LexCmpW.time ks[i].length ≤ LexCmpW.time ℓ := by
    unfold LexCmpW.time
    have := hℓ _ (List.getElem_mem hlt)
    omega
  unfold countBody
  wram_exec [ypk, yone, hi, hQ, ypkey]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cPa = Q := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Pkey := by subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ addr → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ cPa := fun h => by subst h; simp at hq
    have n₂ : q ≠ cPb := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  wram_call (LexCmpW.exec_rename hw (natBank (k := 16) (n := 40) (by norm_num))
    (natBank_injective _) x₁ (l₁ := ks[i]) (l₂ := k) (f := F)
    (by show WordListAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁]; exact hPi)
    (by show WordListAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁, hmem]; exact hkey) hfit)
    with y₁ ⟨hres, hmem₁, -, -, hout₁⟩
  have hres' : y₁.regs cRes = cmpCode ks[i] k := hres
  have k₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ addr → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (reg_ne hq), g₁ q hq h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), yone]
  have y₁i : y₁.regs idx = i := by rw [k₁ idx (by decide) (by decide), hi]
  have y₁c : y₁.regs cnt = (((es.zip ks).take i).filter (keyP k)).length := by
    rw [k₁ cnt (by decide) (by decide), hc]
  have hm₁ : y₁.mem = x₀.mem := by rw [hmem₁, em₁, hmem]
  have hZi : (es.zip ks)[i]'(by rw [List.length_zip]; omega) = (es[i]'(by omega), ks[i]) :=
    getElem_zip_of_length hlen hlt
  have hiZ : i < (es.zip ks).length := by rw [List.length_zip]; omega
  obtain ⟨o, hov⟩ : ∃ o, y₁.regs cRes = o := ⟨_, rfl⟩
  rw [hres'] at hov
  by_cases h1 : ks[i] = k
  · have ho : o = 1 := by rw [← hov]; exact cmpCode_eq_one_iff.2 h1
    have hp : keyP k (es.zip ks)[i] = true := by rw [hZi]; simp [keyP, h1]
    have hstep := filter_take_succ_of_pos (keyP k) hiZ hp
    wram_exec [hov, ho, y₁one, y₁c, y₁i]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp [hm₁], ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      rw [hstep, List.length_append, List.length_singleton]
  · have ho : o ≠ 1 := by rw [← hov]; exact fun h => h1 (cmpCode_eq_one_iff.1 h)
    have hp : keyP k (es.zip ks)[i] = false := by rw [hZi]; simp [keyP, h1]
    have hstep := filter_take_succ_of_neg (keyP k) hiZ hp
    wram_exec [hov, ho, y₁one, y₁c, y₁i]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp [hm₁], ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      rw [hstep]
      exact y₁c

/-- The invariant of the copying scan after `i` entries (`m₁`: the memory at its start). -/
private def PInv (x₀ : Data 40) (Z : List ((ℕ × ℕ) × List ℕ)) (k : List ℕ) (F : ℕ)
    (m₁ : ℕ → ℕ) (i : ℕ) (y : Data 40) : Prop :=
  (∀ q : Fin 40, 16 ≤ q.val → q ≠ idx → q ≠ pos → q ≠ addr → q ≠ u → y.regs q = x₀.regs q) ∧
    y.regs pos = F + 1 + 2 * ((Z.take i).filter (keyP k)).length ∧
    (∀ t (ht : t < ((Z.take i).filter (keyP k)).length),
      y.mem (F + 1 + 2 * t) = (((Z.take i).filter (keyP k))[t]).1.1 ∧
      y.mem (F + 2 + 2 * t) = (((Z.take i).filter (keyP k))[t]).1.2) ∧
    ∀ c, (c < F + 1 ∨ F + 1 + 2 * ((Z.take i).filter (keyP k)).length ≤ c) → y.mem c = m₁ c

set_option maxHeartbeats 4000000 in
private theorem copy_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 40} {es : List (ℕ × ℕ)}
    {ks : List (List ℕ)} {k : List ℕ} {Pe Pk Pkey F ℓ : ℕ} (hpe : x₀.regs pe = Pe)
    (hpk : x₀.regs pk = Pk) (hpkey : x₀.regs pkey = Pkey) (hone : x₀.regs one = 1)
    (he : PairListAt w x₀.mem Pe es F)
    (hks : WordListListAt w x₀.mem Pk ks F) (hkey : WordListAt w x₀.mem Pkey k F)
    (hlen : es.length = ks.length) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w (F + 1 + 2 * ks.length))
    (y : Data 40) (hy : PInv x₀ (es.zip ks) k F x₀.mem (y.regs idx) y)
    (hlt : y.regs idx < ks.length) :
    ∃ z, ExecWithin w copyBody y z (LexCmpW.time ℓ + 20) ∧
      PInv x₀ (es.zip ks) k F x₀.mem (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨hkeep, hpos, hwr, hfr⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs idx = i := ⟨_, rfl⟩
  rw [hi] at hpos hwr hfr hlt ⊢
  set fl := ((es.zip ks).take i).filter (keyP k) with hfl
  have hfllt : fl.length ≤ i := (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have ypk : y.regs pk = Pk := by
    rw [hkeep pk (by decide) (by decide) (by decide) (by decide) (by decide), hpk]
  have ype : y.regs pe = Pe := by
    rw [hkeep pe (by decide) (by decide) (by decide) (by decide) (by decide), hpe]
  have ypkey : y.regs pkey = Pkey := by
    rw [hkeep pkey (by decide) (by decide) (by decide) (by decide) (by decide), hpkey]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hKF := hks.1
  have hEF := he.1
  have ylow : ∀ c < F, y.mem c = x₀.mem c := fun c hc => hfr c (Or.inl (by omega))
  have hPi : WordListAt w y.mem (y.mem (Pk + 1 + i)) ks[i] F := by
    rw [ylow _ (by omega)]
    exact (hks.2.2 i hlt).mono_mem ylow
  have hkey' : WordListAt w y.mem Pkey k F := hkey.mono_mem ylow
  obtain ⟨Q, hQ⟩ : ∃ Q, y.mem (Pk + 1 + i) = Q := ⟨_, rfl⟩
  rw [hQ] at hPi
  have hie : i < es.length := by omega
  have he1 : y.mem (Pe + 1 + 2 * i) = (es[i]).1 := by
    rw [ylow _ (by omega)]; exact (he.2.2 i hie).1
  have he2 : y.mem (Pe + 2 + 2 * i) = (es[i]).2 := by
    rw [ylow _ (by omega)]; exact (he.2.2 i hie).2
  have f1 : Fits w (Pk + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pk + 1 + i) := hfit.of_le (by omega)
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  have f4 : Fits w (i + i) := hfit.of_le (by omega)
  have f5 : Fits w (Pe + (i + i)) := hfit.of_le (by omega)
  have f6 : Fits w (Pe + (i + i) + 1) := hfit.of_le (by omega)
  have f7 : Fits w (Pe + (i + i) + 1 + 1) := hfit.of_le (by omega)
  have f8 : Fits w (F + 1 + 2 * fl.length + 1) := hfit.of_le (by omega)
  have f9 : Fits w (F + 1 + 2 * fl.length + 1 + 1) := hfit.of_le (by omega)
  have htl : LexCmpW.time ks[i].length ≤ LexCmpW.time ℓ := by
    unfold LexCmpW.time
    have := hℓ _ (List.getElem_mem hlt)
    omega
  unfold copyBody
  wram_exec [ypk, yone, hi, hQ, ypkey]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cPa = Q := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Pkey := by subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ addr → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ cPa := fun h => by subst h; simp at hq
    have n₂ : q ≠ cPb := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  wram_call (LexCmpW.exec_rename hw (natBank (k := 16) (n := 40) (by norm_num))
    (natBank_injective _) x₁ (l₁ := ks[i]) (l₂ := k) (f := F)
    (by show WordListAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁]; exact hPi)
    (by show WordListAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁]; exact hkey')
    (hfit.of_le (by omega)))
    with y₁ ⟨hres, hmem₁, -, -, hout₁⟩
  have hres' : y₁.regs cRes = SW19W.cmpCode ks[i] k := hres
  have k₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ addr → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (reg_ne hq), g₁ q hq h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), yone]
  have y₁i : y₁.regs idx = i := by rw [k₁ idx (by decide) (by decide), hi]
  have y₁pe : y₁.regs pe = Pe := by rw [k₁ pe (by decide) (by decide), ype]
  have y₁pos : y₁.regs pos = F + 1 + 2 * fl.length := by rw [k₁ pos (by decide) (by decide), hpos]
  have hm₁ : y₁.mem = y.mem := by rw [hmem₁, em₁]
  have hZi : (es.zip ks)[i]'(by rw [List.length_zip]; omega) = (es[i]'(by omega), ks[i]) :=
    getElem_zip_of_length hlen hlt
  have hiZ : i < (es.zip ks).length := by rw [List.length_zip]; omega
  have he1' : y₁.mem (Pe + (i + i) + 1) = (es[i]).1 := by
    rw [hm₁, show Pe + (i + i) + 1 = Pe + 1 + 2 * i by omega]; exact he1
  obtain ⟨o, hov⟩ : ∃ o, y₁.regs cRes = o := ⟨_, rfl⟩
  rw [hres'] at hov
  by_cases h1 : ks[i] = k
  · have ho : o = 1 := by rw [← hov]; exact cmpCode_eq_one_iff.2 h1
    have hp : keyP k (es.zip ks)[i] = true := by rw [hZi]; simp [keyP, h1]
    have hstep := filter_take_succ_of_pos (keyP k) hiZ hp
    rw [← hfl] at hstep
    have he2' : Function.update y₁.mem (F + 1 + 2 * fl.length) (es[i]).1 (Pe + (i + i) + 1 + 1) =
        (es[i]).2 := by
      rw [Function.update_of_ne (by omega), hm₁, show Pe + (i + i) + 1 + 1 = Pe + 2 + 2 * i by omega]
      exact he2
    have he2'' : y₁.mem (Pe + (i + i) + 1 + 1) = (es[i]).2 := by
      rw [hm₁, show Pe + (i + i) + 1 + 1 = Pe + 2 + 2 * i by omega]
      exact he2
    wram_exec [hov, ho, y₁one, y₁i, y₁pe, y₁pos, he1', he2', he2'']
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, ?_, fun t ht => ?_, fun c hc => ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      rw [hstep, List.length_append, List.length_singleton]
      omega
    · have eget := List.getElem_of_eq hstep ht
      have ht' : t < fl.length + 1 := by
        have := ht; rw [hstep, List.length_append, List.length_singleton] at this; exact this
      rw [eget]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with ht'' | rfl
      · have hw1 := hwr t ht''
        rw [List.getElem_append_left ht'']
        wram_simp
        rw [hm₁]
        exact hw1
      · rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_singleton, hZi]
        wram_simp
    · rw [hstep, List.length_append, List.length_singleton] at hc
      wram_simp
      rw [hm₁]
      exact hfr c (by omega)
  · have ho : o ≠ 1 := by rw [← hov]; exact fun h => h1 (cmpCode_eq_one_iff.1 h)
    have hp : keyP k (es.zip ks)[i] = false := by rw [hZi]; simp [keyP, h1]
    have hstep := filter_take_succ_of_neg (keyP k) hiZ hp
    rw [← hfl] at hstep
    wram_exec [hov, ho, y₁one, y₁i]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, ?_, fun t ht => ?_, fun c hc => ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      rw [hstep, y₁pos]
    · have eget := List.getElem_of_eq hstep ht
      have ht' : t < fl.length := by have := ht; rw [hstep] at this; exact this
      rw [eget]
      wram_simp
      rw [hm₁]
      exact hwr t ht'
    · rw [hstep] at hc
      wram_simp
      rw [hm₁]
      exact hfr c hc

set_option maxHeartbeats 4000000 in
/-- **The class of one key on the word RAM.** With the entries `es` at `pe` (`PairListAt`), their
keys `ks` at `pk` (`WordListListAt`, `|ks| = |es|`, each of length at most `ℓ`) and a key `k` at
`pkey`, all below the frontier `f`, the program writes the block `classOf es ks k` (`PairListAt`) at
`f` (left in `res`), ending exactly at `f + 1 + 2 |classOf es ks k|`, within `time |ks| ℓ`
instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {es : List (ℕ × ℕ)} {ks : List (List ℕ)}
    {k : List ℕ} {f ℓ : ℕ} (hf : x.regs frontier = f) (he : PairListAt w x.mem (x.regs pe) es f)
    (hks : WordListListAt w x.mem (x.regs pk) ks f) (hkey : WordListAt w x.mem (x.regs pkey) k f)
    (hlen : es.length = ks.length) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w (f + 1 + 2 * ks.length)) :
    ∃ y, ExecWithin w program x y (time ks.length ℓ) ∧ y.regs res = f ∧
      PairListAt w y.mem f (classOf es ks k) (y.regs frontier) ∧
      y.regs frontier = f + 1 + 2 * (classOf es ks k).length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pe = x.regs pe ∧ y.regs pk = x.regs pk ∧ y.regs pkey = x.regs pkey := by
  obtain ⟨Pe, hPe⟩ : ∃ v, x.regs pe = v := ⟨_, rfl⟩
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs pk = v := ⟨_, rfl⟩
  obtain ⟨Pkey, hPkey⟩ : ∃ v, x.regs pkey = v := ⟨_, rfl⟩
  rw [hPe] at he
  rw [hPk] at hks
  rw [hPkey] at hkey
  have hKF := hks.1
  have hEF := he.1
  have hnv := hks.2.1
  have f1 : Fits w 1 := fits_one (by omega)
  have ff : Fits w (f + 1) := hfit.of_le (by omega)
  have hfitf : Fits w f := hfit.of_le (by omega)
  set Z := es.zip ks with hZ
  have hZlen : Z.length = ks.length := by rw [hZ, List.length_zip]; omega
  have htm : time ks.length ℓ =
      ks.length * (LexCmpW.time ℓ + 10 + 2) + 2 + ks.length * (LexCmpW.time ℓ + 20 + 2) + 2 + 16 :=
    rfl
  unfold program
  wram_exec [hPk, hnv]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀pk : y₀.regs pk = Pk := by subst hy₀; wram_simp [hPk]
  have y₀pe : y₀.regs pe = Pe := by subst hy₀; wram_simp [hPe]
  have y₀pkey : y₀.regs pkey = Pkey := by subst hy₀; wram_simp [hPkey]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀n : y₀.regs n = ks.length := by subst hy₀; wram_simp
  have y₀c : y₀.regs cnt = 0 := by subst hy₀; wram_simp
  have y₀i : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have y₀f : y₀.regs frontier = f := by subst hy₀; wram_simp [hf]
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have hI₀ : CInv y₀ Z k (y₀.regs idx) y₀ := by
    rw [y₀i]
    exact ⟨fun _ _ _ _ _ _ => rfl, rfl, by rw [y₀c]; simp⟩
  obtain ⟨z, hz, ⟨hzk, hzm, hzc⟩, -⟩ := ExecWithin.loop_count (index := idx) (limit := n)
    (N := ks.length) (T := LexCmpW.time ℓ + 10) (body := countBody) (CInv y₀ Z k)
    (fun y hy => by
      rw [hy.1 n (by decide) (by decide) (by decide) (by decide) (by decide), y₀n])
    (fun y hy hlt => count_step hw y₀pk y₀pkey y₀one (by rw [em₀]; exact hks)
      (by rw [em₀]; exact hkey) hlen hℓ hfitf y hy hlt)
    (by omega) hI₀
  rw [y₀i, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  rw [List.take_of_length_le (by omega)] at hzc
  have zf : z.regs frontier = f := by
    rw [hzk frontier (by decide) (by decide) (by decide) (by decide) (by decide), y₀f]
  have zone : z.regs one = 1 := by
    rw [hzk one (by decide) (by decide) (by decide) (by decide) (by decide), y₀one]
  have hzm' : z.mem = x.mem := by rw [hzm, em₀]
  have hcle : (Z.filter (keyP k)).length ≤ ks.length := by
    rw [← hZlen]; exact List.length_filter_le _ _
  wram_exec [zf, hzc, zone]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁pk : y₁.regs pk = Pk := by
    subst hy₁; wram_simp
    rw [hzk pk (by decide) (by decide) (by decide) (by decide) (by decide), y₀pk]
  have y₁pe : y₁.regs pe = Pe := by
    subst hy₁; wram_simp
    rw [hzk pe (by decide) (by decide) (by decide) (by decide) (by decide), y₀pe]
  have y₁pkey : y₁.regs pkey = Pkey := by
    subst hy₁; wram_simp
    rw [hzk pkey (by decide) (by decide) (by decide) (by decide) (by decide), y₀pkey]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [zone]
  have y₁n : y₁.regs n = ks.length := by
    subst hy₁; wram_simp
    rw [hzk n (by decide) (by decide) (by decide) (by decide) (by decide), y₀n]
  have y₁i : y₁.regs idx = 0 := by subst hy₁; wram_simp
  have y₁pos : y₁.regs pos = f + 1 := by subst hy₁; wram_simp [zf]
  have y₁res : y₁.regs res = f := by subst hy₁; wram_simp [zf]
  have em₁ : y₁.mem = Function.update x.mem f (Z.filter (keyP k)).length := by
    subst hy₁; wram_simp [zf, hzc, hzm']
  have y₁low : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by
    rw [em₁, Function.update_of_ne (by omega)]
  have hI₁ : PInv y₁ Z k f y₁.mem (y₁.regs idx) y₁ := by
    rw [y₁i]
    refine ⟨fun _ _ _ _ _ _ => rfl, by rw [y₁pos]; simp, fun t ht => by simp at ht,
      fun c _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨hz₂k, hz₂pos, hz₂wr, hz₂fr⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := n) (N := ks.length) (T := LexCmpW.time ℓ + 20) (body := copyBody)
    (PInv y₁ Z k f y₁.mem)
    (fun y hy => by
      rw [hy.1 n (by decide) (by decide) (by decide) (by decide) (by decide), y₁n])
    (fun y hy hlt => copy_step hw y₁pe y₁pk y₁pkey y₁one
      ((he.mono_mem y₁low).mono (by omega)) ((hks.mono_mem y₁low).mono (by omega))
      ((hkey.mono_mem y₁low).mono (by omega)) hlen hℓ hfit y hy hlt)
    (by omega) hI₁
  rw [y₁i, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  rw [List.take_of_length_le (by omega)] at hz₂pos hz₂wr hz₂fr
  have hcls : (classOf es ks k) = (Z.filter (keyP k)).map Prod.fst := rfl
  wram_exec [hz₂pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hz₂k res (by decide) (by decide) (by decide) (by decide) (by decide), y₁res]
  · rw [hcls]
    refine ⟨by wram_simp; rw [List.length_map], ?_, fun t ht => ?_⟩
    · wram_simp
      rw [hz₂fr f (Or.inl (by omega)), em₁, Function.update_self, List.length_map]
    · rw [List.length_map] at ht
      wram_simp
      simp only [List.getElem_map]
      exact hz₂wr t ht
  · wram_simp
    rw [hcls, List.length_map]
  · intro c hc
    wram_simp
    rw [hz₂fr c (Or.inl (by omega)), y₁low c hc]
  · wram_simp
    rw [hz₂k pe (by decide) (by decide) (by decide) (by decide) (by decide), y₁pe, hPe]
  · wram_simp
    rw [hz₂k pk (by decide) (by decide) (by decide) (by decide) (by decide), y₁pk, hPk]
  · wram_simp
    rw [hz₂k pkey (by decide) (by decide) (by decide) (by decide) (by decide), y₁pkey, hPkey]

/-- `BlockW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 40 → Fin r) (hg : g.Injective) (x : Data r)
    {es : List (ℕ × ℕ)} {ks : List (List ℕ)} {k : List ℕ} {f ℓ : ℕ}
    (hf : x.regs (g frontier) = f) (he : PairListAt w x.mem (x.regs (g pe)) es f)
    (hks : WordListListAt w x.mem (x.regs (g pk)) ks f)
    (hkey : WordListAt w x.mem (x.regs (g pkey)) k f)
    (hlen : es.length = ks.length) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w (f + 1 + 2 * ks.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time ks.length ℓ) ∧ y.regs (g res) = f ∧
      PairListAt w y.mem f (classOf es ks k) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + 2 * (classOf es ks k).length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pe) = x.regs (g pe) ∧
      y.regs (g pk) = x.regs (g pk) ∧ y.regs (g pkey) = x.regs (g pkey) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf he hks hkey hlen hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end BlockW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
