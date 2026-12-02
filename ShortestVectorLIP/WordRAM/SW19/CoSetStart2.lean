import ShortestVectorLIP.WordRAM.SW19.CoSetKey2

/-!
# [SW19, Lemma 15] on the word RAM: classes, records and collections of CL_Set (M9, W5)

Pieces of the first transition of CL_Set (`setCoStart`). It proves no numbered statement of [SW19]
or of the paper.

## Classes of stored entries

`OrdClassesW` and `BundlesW` (`WordRAM/SW19/CoSetClasses2.lean`, `CoSetClasses3.lean`) partition
the pointer pairs of a stored CL_Set list by keys. `CoSet.forall₂_ordClasses_zip`,
`CoSet.forall₂_bundles_zip`: the classes of the pointer pairs correspond, class by class and entry
by entry, to the classes of the entries (`ordClasses key L`, `bundles key L`). With
`CoSet.SetListAt.ptrs` and `CoSet.setListListAt_of` this gives the classes as stored CL_Set lists.

## `CoSet.RecsW` (16 registers)

From a list of CL_Set lists `bs` (`SetListListAt`) and two sets of vertices `A'`, `C'`, the array
of the instances `⟨b, A', C'⟩` (`SetInstListAt`): the array `[c, →rec₀, …]` and the records
`[→b, →A', →C']` after it. `time c = 13 c + 16`, `4 c + 1` cells.

## `CoSet.CollStartW kd` (16 registers)

The first request of a collection (kinds `4`, `5`): the request `[4, N, →bis[0], →D]`, the frame
`[4, kd, →r, →bis, 0, 0, →X, →Y]` and the call record. `time = 50`, `15` cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Classes of entries given by pointers -/

section LevelF

variable {α β : Type*} {R : α → β → Prop}

theorem zip_map_key_eq {es : List α} {L : List β} (key : β → List ℕ)
    (hlen : es.length = L.length) :
    es.zip (L.map key) = (es.zip L).map fun p => (p.1, key p.2) := by
  induction es generalizing L with
  | nil => rfl
  | cons a es ih =>
    cases L with
    | nil => simp at hlen
    | cons b L =>
      simp only [List.map_cons, List.zip_cons_cons, List.length_cons] at hlen ⊢
      rw [ih (by omega)]

/-- **The bundles of related entries correspond**: if `es` and `L` are related entry by entry, the
bundles of the pairs `(e, key l)` by the key, projected to the `e`, are related class by class to
the bundles of `L`. -/
theorem forall₂_bundles_zip (key : β → List ℕ) {es : List α} {L : List β}
    (h : List.Forall₂ R es L) :
    List.Forall₂ (List.Forall₂ R) ((bundles Prod.snd (es.zip (L.map key))).map (List.map Prod.fst))
      (bundles key L) := by
  obtain ⟨hlen, hz⟩ := List.forall₂_iff_zip.1 h
  have e1 : es = (es.zip L).map Prod.fst := (List.map_fst_zip (by omega)).symm
  have e2 : L = (es.zip L).map Prod.snd := (List.map_snd_zip (by omega)).symm
  rw [zip_map_key_eq key hlen, bundles_map]
  conv => rhs; rw [e2, bundles_map]
  have ek : (Prod.snd ∘ fun p : α × β => (p.1, key p.2)) = key ∘ Prod.snd := rfl
  rw [ek, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro c hc
  rw [Function.comp_apply, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro p hp
  exact hz (mem_of_mem_bundles hc hp)

/-- **The classes of related entries correspond** (ordered partitions). -/
theorem forall₂_ordClasses_zip (key : β → List ℕ) {es : List α} {L : List β}
    (h : List.Forall₂ R es L) :
    List.Forall₂ (List.Forall₂ R)
      ((ordClasses Prod.snd (es.zip (L.map key))).map (List.map Prod.fst)) (ordClasses key L) := by
  obtain ⟨hlen, hz⟩ := List.forall₂_iff_zip.1 h
  have e2 : L = (es.zip L).map Prod.snd := (List.map_snd_zip (by omega)).symm
  rw [zip_map_key_eq key hlen, ordClasses_map]
  conv => rhs; rw [e2, ordClasses_map]
  have ek : (Prod.snd ∘ fun p : α × β => (p.1, key p.2)) = key ∘ Prod.snd := rfl
  rw [ek, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro c hc
  rw [Function.comp_apply, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro p hp
  exact hz (mem_of_mem_ordClasses hc hp)

end LevelF

section Ptrs

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- The pointer pairs of a stored CL_Set list of `n` entries at `q`. -/
def setPtrs (m : ℕ → ℕ) (q n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun j => (m (q + 1 + 2 * j), m (q + 2 + 2 * j))

/-- A pointer pair encodes an entry. -/
def PtrRel (w : ℕ) (m : ℕ → ℕ) (f : ℕ) {N : ℕ} (e : ℕ × ℕ) (p : LCoset N × LCoset N) : Prop :=
  LCosetAt w m e.1 p.1 f ∧ LCosetAt w m e.2 p.2 f

theorem PtrRel.mono_mem {f : ℕ} {e : ℕ × ℕ} {p : LCoset N × LCoset N} (h : PtrRel w m f e p)
    (hm : ∀ a < f, m' a = m a) : PtrRel w m' f e p :=
  ⟨h.1.mono_mem hm, h.2.mono_mem hm⟩

theorem PtrRel.mono {f f' : ℕ} {e : ℕ × ℕ} {p : LCoset N × LCoset N} (h : PtrRel w m f e p)
    (hf : f ≤ f') : PtrRel w m f' e p :=
  ⟨h.1.mono hf, h.2.mono hf⟩

@[simp]
theorem length_setPtrs (m : ℕ → ℕ) (q n : ℕ) : (setPtrs m q n).length = n := by
  simp [setPtrs]

/-- **A stored CL_Set list is a list of pointer pairs** encoding its entries. -/
theorem SetListAt.ptrs {q f : ℕ} {L : List (LCoset N × LCoset N)} (h : SetListAt w m q L f) :
    PairListAt w m q (setPtrs m q L.length) f ∧
      List.Forall₂ (PtrRel w m f) (setPtrs m q L.length) L := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨⟨by simp; omega, by simp [hlen], fun k hk => ?_⟩, ?_⟩
  · simp [setPtrs]
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, setPtrs, List.getElem_map, List.getElem_range]
    exact hL i h₂

/-- A list of pointer pairs encoding entries is a stored CL_Set list. -/
theorem setListAt_of_ptrs {q f : ℕ} {es : List (ℕ × ℕ)} {L : List (LCoset N × LCoset N)}
    (h : PairListAt w m q es f) (hr : List.Forall₂ (PtrRel w m f) es L) :
    SetListAt w m q L f := by
  obtain ⟨hlen, hr⟩ := List.forall₂_iff_get.1 hr
  obtain ⟨hq, hl, hc⟩ := h
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hk' : k < es.length := by omega
  obtain ⟨c1, c2⟩ := hc k hk'
  have := hr k hk' hk
  simp only [List.get_eq_getElem] at this
  rw [c1, c2]
  exact this

/-- **Classes of pointer pairs encoding classes of entries are stored CL_Set lists.** -/
theorem setListListAt_of {q f : ℕ} {E : List (List (ℕ × ℕ))}
    {bs : List (List (LCoset N × LCoset N))} (h : PairListListAt w m q E f)
    (hr : List.Forall₂ (List.Forall₂ (PtrRel w m f)) E bs) : SetListListAt w m q bs f := by
  obtain ⟨hlen, hr⟩ := List.forall₂_iff_get.1 hr
  obtain ⟨hq, hl, hc⟩ := h
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hk' : k < E.length := by omega
  have := hr k hk' hk
  simp only [List.get_eq_getElem] at this
  exact setListAt_of_ptrs (hc k hk') this

end Ptrs

/-! ### `RecsW`: the instances of the classes -/

namespace RecsW

/-- Input: the classes (`SetListListAt`; kept). -/
abbrev pq : Fin 16 := 0
/-- Input: the first set of vertices (kept). -/
abbrev pa : Fin 16 := 1
/-- Input: the second set of vertices (kept). -/
abbrev pb : Fin 16 := 2
/-- The frontier. -/
abbrev frontier : Fin 16 := 3
/-- Output: the array of the instances. -/
abbrev res : Fin 16 := 4
/-- Constant one. -/
abbrev one : Fin 16 := 5
/-- The number of classes. -/
abbrev n : Fin 16 := 6
/-- The class. -/
abbrev j : Fin 16 := 7
/-- Scratch. -/
abbrev t : Fin 16 := 8
/-- Scratch. -/
abbrev u : Fin 16 := 9
/-- The next record. -/
abbrev rec : Fin 16 := 10

/-- One class: its array cell and its record `[→b, →A', →C']`. -/
def body : Code .standard 16 := ram[
  t ← res + one; t ← t + j; *t ← rec; u ← pq + one; u ← u + j; u ← *u; *rec ← u;
  t ← rec + one; *t ← pa; t ← t + one; *t ← pb; rec ← t + one; j ← j + one ]

/-- **The instances of the classes.** -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; n ← *pq; *res ← n; rec ← res + one; rec ← rec + n; j ← #0;
  while j < n do [ ⟪body⟫ ]; frontier ← rec ]

/-- The instruction bound for `c` classes. -/
def time (c : ℕ) : ℕ := c * (13 + 2) + 16

/-- The cells written for `c` classes. -/
def alloc (c : ℕ) : ℕ := 4 * c + 1

/-- The invariant after `k` classes. -/
def Inv (x₀ : Data 16) (F c Q a b : ℕ) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 16) : Prop :=
  y.regs rec = F + 1 + c + 3 * k ∧ (∀ d < F + 1, y.mem d = m₀ d) ∧
    (∀ i < k, y.mem (F + 1 + i) = F + 1 + c + 3 * i ∧ y.mem (F + 1 + c + 3 * i) = m₀ (Q + 1 + i) ∧
      y.mem (F + 1 + c + 3 * i + 1) = a ∧ y.mem (F + 1 + c + 3 * i + 2) = b) ∧
    ∀ r : Fin 16, r ≠ t → r ≠ u → r ≠ rec → r ≠ j → y.regs r = x₀.regs r

theorem step {w : ℕ} {x₀ : Data 16} {F c Q a b : ℕ} {m₀ : ℕ → ℕ}
    (hres : x₀.regs res = F) (hone : x₀.regs one = 1) (hq : x₀.regs pq = Q) (ha : x₀.regs pa = a)
    (hb : x₀.regs pb = b) (hQ : Q + 1 + c ≤ F) (hfit : Fits w (F + 4 * c + 1)) (y : Data 16)
    (hy : Inv x₀ F c Q a b m₀ (y.regs j) y) (hlt : y.regs j < c) :
    ∃ z, ExecWithin w body y z 13 ∧ Inv x₀ F c Q a b m₀ (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yrec, ylow, ywr, yregs⟩ := hy
  have yres : y.regs res = F := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide), hres]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have yq : y.regs pq = Q := by rw [yregs pq (by decide) (by decide) (by decide) (by decide), hq]
  have ya : y.regs pa = a := by rw [yregs pa (by decide) (by decide) (by decide) (by decide), ha]
  have yb : y.regs pb = b := by rw [yregs pb (by decide) (by decide) (by decide) (by decide), hb]
  have hblk : y.mem (Q + 1 + k) = m₀ (Q + 1 + k) := ylow _ (by omega)
  have f1 : Fits w (F + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + c + 3 * k + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [yres, yone, yq, ya, yb, yrec, hk, hblk]
  refine ⟨⟨by wram_simp; omega, fun d hd => ?_, fun i hi => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩,
    by wram_simp⟩
  · wram_simp
    exact ylow d hd
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨w1, w2, w3, w4⟩ := ywr i hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp <;> assumption
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp
  · wram_simp
    exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 4000000 in
/-- **The instances of the classes on the word RAM**: from the classes `bs` at `pq`
(`SetListListAt`) and the sets `A'`, `C'` at `pa`, `pb`, below the frontier `f`, the array of the
instances `⟨b, A', C'⟩` at `f` (`SetInstListAt`), ending at `f + 4 |bs| + 1`. -/
theorem exec {w : ℕ} (x : Data 16) {N f : ℕ} {bs : List (List (LCoset N × LCoset N))}
    {A' C' : Finset (Fin N)} (hf : x.regs frontier = f)
    (hbs : SetListListAt w x.mem (x.regs pq) bs f) (hA : VSetAt w x.mem (x.regs pa) A' f)
    (hC : VSetAt w x.mem (x.regs pb) C' f) (hfit : Fits w (f + alloc bs.length)) :
    ∃ y, ExecWithin w program x y (time bs.length) ∧ y.regs res = f ∧
      SetInstListAt w y.mem f (bs.map fun b => (⟨b, A', C'⟩ : SetInst N)) (y.regs frontier) ∧
      y.regs frontier = f + alloc bs.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hQ] at hbs ⊢
  rw [ha] at hA ⊢
  rw [hb] at hC ⊢
  obtain ⟨c, hc⟩ : ∃ v, bs.length = v := ⟨_, rfl⟩
  have hal : alloc c = 4 * c + 1 := rfl
  rw [hc] at hfit ⊢
  have hQf := hbs.1
  have hQc := hbs.2.1
  rw [hc] at hQf hQc
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fN : Fits w (f + 4 * c + 1) := hfit.of_le (by omega)
  have fc : Fits w (f + 1 + c) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hQ, hQc]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have y₁n : y₁.regs n = c := by subst hy₁; wram_simp [hQc]
  have y₁f : y₁.mem f = c := by subst hy₁; wram_simp [hQc]
  have y₁low : ∀ d < f, y₁.mem d = x.mem d := fun d hd => by subst hy₁; wram_simp
  have hI₀ : Inv y₁ f c Q a b y₁.mem (y₁.regs j) y₁ := by
    rw [y₁j]
    refine ⟨by subst hy₁; wram_simp [hQc], fun d _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun r _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂rec, y₂low, y₂wr, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := n) (body := body) (N := c) (T := 13)
      (Inv y₁ f c Q a b y₁.mem)
      (fun y hy => by rw [hy.2.2.2 n (by decide) (by decide) (by decide) (by decide), y₁n])
      (step (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hQ])
        (by subst hy₁; wram_simp [ha]) (by subst hy₁; wram_simp [hb]) (by omega) fN)
      (by omega) hI₀
  rw [y₁j, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have y₂res : y₂.regs res = f := by
    rw [y₂regs res (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have y₂q : y₂.regs pq = Q := by
    rw [y₂regs pq (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hQ]
  have y₂a : y₂.regs pa = a := by
    rw [y₂regs pa (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [ha]
  have y₂b : y₂.regs pb = b := by
    rw [y₂regs pb (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hb]
  have y₂lo : ∀ d < f, y₂.mem d = x.mem d := fun d hd => by
    rw [y₂low d (by omega), y₁low d hd]
  wram_exec [y₂rec]
  refine ⟨by unfold time; omega, by wram_simp [y₂res], ?_, by wram_simp; omega,
    fun d hd => by wram_simp; exact y₂lo d hd, by wram_simp [y₂q, hQ], by wram_simp [y₂a, ha],
    by wram_simp [y₂b, hb]⟩
  wram_simp
  refine ⟨by simp; omega, by rw [y₂low f (by omega), y₁f]; simp [hc], fun k hk => ?_⟩
  simp only [List.length_map] at hk
  rw [hc] at hk
  obtain ⟨w1, w2, w3, w4⟩ := y₂wr k hk
  rw [w1]
  simp only [List.getElem_map]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · show SetListAt w y₂.mem (y₂.mem (f + 1 + c + 3 * k)) bs[k] (f + 1 + c + 3 * c)
    rw [w2, y₁low _ (by omega)]
    exact ((hbs.2.2 k (by omega)).mono_mem y₂lo).mono (by omega)
  · show VSetAt w y₂.mem (y₂.mem (f + 1 + c + 3 * k + 1)) A' (f + 1 + c + 3 * c)
    rw [w3]
    exact (hA.mono_mem y₂lo).mono (by omega)
  · show VSetAt w y₂.mem (y₂.mem (f + 1 + c + 3 * k + 2)) C' (f + 1 + c + 3 * c)
    rw [w4]
    exact (hC.mono_mem y₂lo).mono (by omega)

end RecsW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
