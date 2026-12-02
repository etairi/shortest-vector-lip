import ShortestVectorLIP.WordRAM.SW19.Layout
import ShortestVectorLIP.Algorithm.SW19.KeysSer

/-!
# [SW19] on the word RAM: word lists and their lexicographic comparison (M9, W2, part 1)

The canonical keys `cosetKey O C` and the serializations `ser O X` of stage F2
(`Algorithm/SW19/Keys.lean`, `Algorithm/SW19/KeysSer.lean`) are lists of natural numbers, compared
in Mathlib's lexicographic order on `List ℕ` (plan D4). This file fixes their memory layout and
implements the comparison on the word RAM. It proves no numbered statement of [SW19] or of the
paper.

## Layouts

* `WordListAt w m p l f`: a list `l` of words at `p`: the length at `p`, the entry `l[i]` at
  `p + 1 + i`, all below `f` (frames `frame`, `mono_mem`, `mono`; `unique`).
* `WordListListAt w m q L f`: a list of word lists: the length at `q`, a pointer to the word list
  `L[k]` at `q + 1 + k` (pointers may be shared).

## Programs

* `LexCmpW` (16 registers: `pa 0, pb 1, res 2`): the code `cmpCode l₁ l₂` (`0` if `l₁ < l₂`, `1` if
  `l₁ = l₂`, `2` if `l₂ < l₁`) of two word lists, by a scan of the common prefix;
  `time n = 22 n + 26` for `n = |l₁|`; memory unchanged.

## Main results

* `cmpCode_eq_zero_iff`, `cmpCode_eq_one_iff`, `cmpCode_eq_two_iff`: the meaning of the code;
* `LexCmpW.exec`, `LexCmpW.exec_rename`: the comparison refines `cmpCode` exactly.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

/-! ### Word lists -/

/-- **A list of words** `l` at `p`: the cell `p` holds the length and the cell `p + 1 + i` the
entry `l[i]`, all below `f`. The width plays no role (an argument for uniformity with the other
layouts). -/
def WordListAt (_w : ℕ) (m : ℕ → ℕ) (p : ℕ) (l : List ℕ) (f : ℕ) : Prop :=
  p + 1 + l.length ≤ f ∧ m p = l.length ∧ ∀ i (hi : i < l.length), m (p + 1 + i) = l[i]

section WordListFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {l : List ℕ}

/-- A word list at `p` depends only on the cells in `[p, p + 1 + |l|)`. -/
theorem WordListAt.frame (h : WordListAt w m p l f)
    (hm : ∀ a, p ≤ a → a < p + 1 + l.length → m' a = m a) : WordListAt w m' p l f :=
  ⟨h.1, by rw [hm p le_rfl (by omega), h.2.1], fun i hi => by
    rw [hm _ (by omega) (by omega), h.2.2 i hi]⟩

/-- **Frame.** A word list below `f` stays valid when memory below `f` is unchanged. -/
theorem WordListAt.mono_mem (h : WordListAt w m p l f) (hm : ∀ a < f, m' a = m a) :
    WordListAt w m' p l f :=
  h.frame fun a _ ha => hm a (lt_of_lt_of_le ha h.1)

/-- Raising the bound keeps a word list valid. -/
theorem WordListAt.mono (h : WordListAt w m p l f) {f' : ℕ} (hf : f ≤ f') :
    WordListAt w m p l f' :=
  ⟨h.1.trans hf, h.2⟩

/-- The length cell of a word list lies below `f`. -/
theorem WordListAt.lt (h : WordListAt w m p l f) : p < f := by
  have := h.1
  omega

/-- **The memory determines the word list.** -/
theorem WordListAt.unique {f' : ℕ} {l' : List ℕ} (h : WordListAt w m p l f)
    (h' : WordListAt w m p l' f') : l = l' := by
  have hlen : l.length = l'.length := by rw [← h.2.1, h'.2.1]
  refine List.ext_getElem hlen fun i h₁ h₂ => ?_
  rw [← h.2.2 i h₁, h'.2.2 i h₂]

end WordListFrame

/-- **A list of word lists** `L` at `q`: the cell `q` holds the length and the cell `q + 1 + k` a
pointer to the word list `L[k]` (`WordListAt`), all below `f`. -/
def WordListListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (L : List (List ℕ)) (f : ℕ) : Prop :=
  q + 1 + L.length ≤ f ∧ m q = L.length ∧
    ∀ k (hk : k < L.length), WordListAt w m (m (q + 1 + k)) L[k] f

section WordListListFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {q f : ℕ} {L : List (List ℕ)}

/-- **Frame.** A list of word lists below `f` stays valid when memory below `f` is unchanged. -/
theorem WordListListAt.mono_mem (h : WordListListAt w m q L f) (hm : ∀ a < f, m' a = m a) :
    WordListListAt w m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hL k hk).mono_mem hm

/-- Raising the bound keeps a list of word lists valid. -/
theorem WordListListAt.mono (h : WordListListAt w m q L f) {f' : ℕ} (hf : f ≤ f') :
    WordListListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **The memory determines the list of word lists.** -/
theorem WordListListAt.unique {f' : ℕ} {L' : List (List ℕ)} (h : WordListListAt w m q L f)
    (h' : WordListListAt w m q L' f') : L = L' := by
  have hlen : L.length = L'.length := by rw [← h.2.1, h'.2.1]
  exact List.ext_getElem hlen fun k h₁ h₂ => (h.2.2 k h₁).unique (h'.2.2 k h₂)

end WordListListFrame

/-! ### The lexicographic order on word lists (Level F) -/

/-- **The comparison code** of two word lists in Mathlib's lexicographic order on `List ℕ`: `0` if
`l₁ < l₂`, `1` if `l₁ = l₂`, `2` if `l₂ < l₁`. -/
def cmpCode (l₁ l₂ : List ℕ) : ℕ :=
  if l₁ < l₂ then 0 else if l₁ = l₂ then 1 else 2

section CmpCode

variable {l₁ l₂ : List ℕ}

/-- The code is `0` exactly for `l₁ < l₂`. -/
theorem cmpCode_eq_zero_iff : cmpCode l₁ l₂ = 0 ↔ l₁ < l₂ := by
  unfold cmpCode
  by_cases h : l₁ < l₂
  · simp [h]
  · rw [ite_eq_right h]
    split_ifs <;> simp [h]

/-- The code is `1` exactly for `l₁ = l₂`. -/
theorem cmpCode_eq_one_iff : cmpCode l₁ l₂ = 1 ↔ l₁ = l₂ := by
  unfold cmpCode
  by_cases h : l₁ = l₂
  · subst h
    simp
  · by_cases h' : l₁ < l₂ <;> simp [h, h']

/-- The code is `2` exactly for `l₂ < l₁`. -/
theorem cmpCode_eq_two_iff : cmpCode l₁ l₂ = 2 ↔ l₂ < l₁ := by
  unfold cmpCode
  rcases lt_trichotomy l₁ l₂ with h | rfl | h
  · simp [h, lt_asymm h]
  · simp
  · simp [h, lt_asymm h, ne_of_gt h]

/-- Lists that agree before the index `k` and differ at `k` are ordered by their entries there. -/
theorem lt_of_agree_of_lt {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length)
    (hpre : ∀ j (hj : j < k), l₁[j]'(by omega) = l₂[j]'(by omega)) (hlt : l₁[k] < l₂[k]) :
    l₁ < l₂ :=
  List.lt_iff_exists.2 (Or.inr ⟨k, h₁, h₂, hpre, hlt⟩)

/-- A proper prefix is smaller. -/
theorem lt_of_agree_of_length_lt (hlen : l₁.length < l₂.length)
    (hpre : ∀ j (hj : j < l₁.length), l₁[j] = l₂[j]'(by omega)) : l₁ < l₂ := by
  refine List.lt_iff_exists.2 (Or.inl ⟨?_, hlen⟩)
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  rw [List.getElem_take]
  exact hpre j h₁

/-- Lists of equal length that agree everywhere are equal. -/
theorem eq_of_agree (hlen : l₁.length = l₂.length)
    (hpre : ∀ j (hj : j < l₁.length), l₁[j] = l₂[j]'(by omega)) : l₁ = l₂ :=
  List.ext_getElem hlen fun j h₁ _ => hpre j h₁

/-- **The comparison code from a scan**, when the lists agree before `k` and differ at `k`. -/
theorem cmpCode_of_ne {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length)
    (hpre : ∀ j (hj : j < k), l₁[j]'(by omega) = l₂[j]'(by omega)) (hne : l₁[k] ≠ l₂[k]) :
    cmpCode l₁ l₂ = if l₁[k] < l₂[k] then 0 else 2 := by
  by_cases hlt : l₁[k] < l₂[k]
  · rw [ite_eq_left hlt]
    exact cmpCode_eq_zero_iff.2 (lt_of_agree_of_lt h₁ h₂ hpre hlt)
  · rw [ite_eq_right hlt]
    have hgt : l₂[k] < l₁[k] := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    exact cmpCode_eq_two_iff.2 (lt_of_agree_of_lt h₂ h₁ (fun j hj => (hpre j hj).symm) hgt)

/-- **The comparison code from a scan**, when `l₁` is a proper prefix of `l₂`. -/
theorem cmpCode_of_prefix (hlen : l₁.length < l₂.length)
    (hpre : ∀ j (hj : j < l₁.length), l₁[j] = l₂[j]'(by omega)) : cmpCode l₁ l₂ = 0 :=
  cmpCode_eq_zero_iff.2 (lt_of_agree_of_length_lt hlen hpre)

/-- **The comparison code from a scan**, when `l₂` is a proper prefix of `l₁`. -/
theorem cmpCode_of_prefix' (hlen : l₂.length < l₁.length)
    (hpre : ∀ j (hj : j < l₂.length), l₁[j]'(by omega) = l₂[j]) : cmpCode l₁ l₂ = 2 :=
  cmpCode_eq_two_iff.2 (lt_of_agree_of_length_lt hlen fun j hj => (hpre j hj).symm)

/-- **The comparison code from a scan**, when the lists agree everywhere. -/
theorem cmpCode_of_agree (hlen : l₁.length = l₂.length)
    (hpre : ∀ j (hj : j < l₁.length), l₁[j] = l₂[j]'(by omega)) : cmpCode l₁ l₂ = 1 :=
  cmpCode_eq_one_iff.2 (eq_of_agree hlen hpre)

end CmpCode

/-! ### `LexCmpW`: comparing two word lists -/

namespace LexCmpW

/-- Input: the address of the first list `l₁` (preserved). -/
abbrev pa : Fin 16 := 0
/-- Input: the address of the second list `l₂` (preserved). -/
abbrev pb : Fin 16 := 1
/-- Output: the code `cmpCode l₁ l₂`. -/
abbrev res : Fin 16 := 2
/-- The length of `l₁`. -/
abbrev n1 : Fin 16 := 3
/-- The length of `l₂`. -/
abbrev n2 : Fin 16 := 4
/-- The length of the common prefix found so far. -/
abbrev k : Fin 16 := 5
/-- The entry of `l₁` at `k`. -/
abbrev a : Fin 16 := 6
/-- The entry of `l₂` at `k`. -/
abbrev b : Fin 16 := 7
/-- Address scratch. -/
abbrev addr : Fin 16 := 8
/-- `1` while the scan goes on. -/
abbrev go : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- Constant zero. -/
abbrev zero : Fin 16 := 11
/-- The address of the first entry of `l₁`. -/
abbrev sa : Fin 16 := 12
/-- The address of the first entry of `l₂`. -/
abbrev sb : Fin 16 := 13

/-- One step of the scan: extend the common prefix by the entry at `k`, or stop. -/
def scanBody : Code .standard 16 := ram[
  if k < n1 then [
    if k < n2 then [
      addr ← sa + k; a ← *addr; addr ← sb + k; b ← *addr;
      if a = b then [ k ← k + one ] else [ go ← zero ] ]
    else [ go ← zero ] ]
  else [ go ← zero ] ]

/-- The scan of the common prefix. -/
def scan : Code .standard 16 := .loop (.eq go one) scanBody

/-- The code from the end of the common prefix. -/
def decideCode : Code .standard 16 := ram[
  if k < n1 then [
    if k < n2 then [ if a < b then [ res ← #0 ] else [ res ← #2 ] ]
    else [ res ← #2 ] ]
  else [
    if k < n2 then [ res ← #0 ] else [ res ← #1 ] ] ]

/-- **Lexicographic comparison** of the word lists at `pa` and `pb`. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; go ← #1; k ← #0; n1 ← *pa; n2 ← *pb; sa ← pa + one; sb ← pb + one;
  ⟪scan⟫; ⟪decideCode⟫ ]

/-- The instruction bound, for a first list of length `n`. -/
def time (n : ℕ) : ℕ := 22 * n + 26

/-- An entry of a list by `getD` is the entry by index. -/
private theorem getD_eq {l : List ℕ} {j : ℕ} (h : j < l.length) : l.getD j 0 = l[j] :=
  List.getD_eq_getElem l 0 h

/-- The invariant of the scan. -/
private def Inv (P₁ P₂ : ℕ) (l₁ l₂ : List ℕ) (m : ℕ → ℕ) (y : Data 16) : Prop :=
  y.regs pa = P₁ ∧ y.regs pb = P₂ ∧ y.regs sa = P₁ + 1 ∧ y.regs sb = P₂ + 1 ∧
    y.regs n1 = l₁.length ∧ y.regs n2 = l₂.length ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.mem = m ∧ y.regs k ≤ l₁.length ∧ y.regs k ≤ l₂.length ∧
    (∀ j < y.regs k, l₁.getD j 0 = l₂.getD j 0) ∧
    (y.regs go = 1 ∨ (y.regs go = 0 ∧ (y.regs k < l₁.length → y.regs k < l₂.length →
      y.regs a = l₁.getD (y.regs k) 0 ∧ y.regs b = l₂.getD (y.regs k) 0 ∧
        y.regs a ≠ y.regs b)))

/-- The measure of the scan. -/
private def μ (l₁ : List ℕ) (y : Data 16) : ℕ := 2 * (l₁.length - y.regs k) + y.regs go

private theorem scanBody_step {w P₁ P₂ f : ℕ} {l₁ l₂ : List ℕ} {m : ℕ → ℕ}
    (h₁ : WordListAt w m P₁ l₁ f) (h₂ : WordListAt w m P₂ l₂ f) (hfit : Fits w f)
    (y : Data 16) (hy : Inv P₁ P₂ l₁ l₂ m y) (hc : (Cond.eq go one).Holds y) :
    ∃ z, ExecWithin w scanBody y z 9 ∧ Inv P₁ P₂ l₁ l₂ m z ∧ μ l₁ z < μ l₁ y := by
  obtain ⟨hpa, hpb, hsa, hsb, hn1, hn2, hone, hzero, hm, hk1, hk2, hpre, hgo⟩ := hy
  have hgo1 : y.regs go = 1 := by simpa [Cond.holds_eq, hone] using hc
  obtain ⟨K, hK⟩ : ∃ K, y.regs k = K := ⟨_, rfl⟩
  rw [hK] at hk1 hk2 hpre
  have hlt1 := h₁.1
  have hlt2 := h₂.1
  refine WP.exists_execWithin ?_
  unfold scanBody
  by_cases c1 : K < l₁.length
  · by_cases c2 : K < l₂.length
    · have r1 : m (P₁ + 1 + K) = l₁.getD K 0 := by rw [h₁.2.2 K c1, getD_eq c1]
      have r2 : m (P₂ + 1 + K) = l₂.getD K 0 := by rw [h₂.2.2 K c2, getD_eq c2]
      have f1 : Fits w (P₁ + 1 + K) := hfit.of_le (by omega)
      have f2 : Fits w (P₂ + 1 + K) := hfit.of_le (by omega)
      have f3 : Fits w (K + 1) := hfit.of_le (by omega)
      by_cases c3 : l₁.getD K 0 = l₂.getD K 0
      · wram_exec [hK, hn1, hn2, hsa, hsb, hm, r1, r2, c3, hone]
        refine ⟨⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hsa], by wram_simp [hsb],
          by wram_simp [hn1], by wram_simp [hn2], by wram_simp [hone], by wram_simp [hzero],
          by wram_simp [hm], by wram_simp [hK]; omega, by wram_simp [hK]; omega, fun j hj => ?_,
          Or.inl (by wram_simp [hgo1])⟩, ?_⟩
        · wram_simp [hK] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hpre j hj
          · exact c3
        · unfold μ
          wram_simp [hgo1, hK]
          omega
      · wram_exec [hK, hn1, hn2, hsa, hsb, hm, r1, r2, c3, hone, hzero]
        refine ⟨⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hsa], by wram_simp [hsb],
          by wram_simp [hn1], by wram_simp [hn2], by wram_simp [hone], by wram_simp [hzero],
          by wram_simp [hm], by wram_simp [hK]; omega, by wram_simp [hK]; omega,
          fun j hj => by wram_simp [hK] at hj; exact hpre j hj,
          Or.inr ⟨by wram_simp [hzero], fun _ _ => ⟨by wram_simp [hK], by wram_simp [hK], ?_⟩⟩⟩,
          ?_⟩
        · wram_simp
          exact c3
        · unfold μ
          wram_simp [hgo1, hzero, hK]
          omega
    · wram_exec [hK, hn1, hn2, hzero]
      refine ⟨⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hsa], by wram_simp [hsb],
        by wram_simp [hn1], by wram_simp [hn2], by wram_simp [hone], by wram_simp [hzero],
        by wram_simp [hm], by wram_simp [hK]; omega, by wram_simp [hK]; omega,
        fun j hj => by wram_simp [hK] at hj; exact hpre j hj,
        Or.inr ⟨by wram_simp [hzero], fun _ h => absurd (by wram_simp [hK] at h; exact h) c2⟩⟩, ?_⟩
      unfold μ
      wram_simp [hgo1, hzero, hK]
      omega
  · wram_exec [hK, hn1, hzero]
    refine ⟨⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hsa], by wram_simp [hsb],
      by wram_simp [hn1], by wram_simp [hn2], by wram_simp [hone], by wram_simp [hzero],
      by wram_simp [hm], by wram_simp [hK]; omega, by wram_simp [hK]; omega,
      fun j hj => by wram_simp [hK] at hj; exact hpre j hj,
      Or.inr ⟨by wram_simp [hzero], fun h _ => absurd (by wram_simp [hK] at h; exact h) c1⟩⟩, ?_⟩
    unfold μ
    wram_simp [hgo1, hzero, hK]
    omega

/-- **Comparison.** With word lists `l₁` at `pa` and `l₂` at `pb` below `f`, `f` fitting a word and
`w ≥ 2`, the program sets `res` to `cmpCode l₁ l₂` within `22 |l₁| + 26` instructions. Memory and
the registers `pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {l₁ l₂ : List ℕ} {f : ℕ}
    (h₁ : WordListAt w x.mem (x.regs pa) l₁ f) (h₂ : WordListAt w x.mem (x.regs pb) l₂ f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time l₁.length) ∧ y.regs res = cmpCode l₁ l₂ ∧
      y.mem = x.mem ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨P₁, hP₁⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ v, x.regs pb = v := ⟨_, rfl⟩
  rw [hP₁] at h₁
  rw [hP₂] at h₂
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have fa : Fits w (P₁ + 1) := hfit.of_le (by have := h₁.1; omega)
  have fb : Fits w (P₂ + 1) := hfit.of_le (by have := h₂.1; omega)
  have hn₁ := h₁.2.1
  have hn₂ := h₂.2.1
  unfold program time
  wram_exec [hP₁, hP₂, hn₁, hn₂]
  refine WP.name fun y hy => ?_
  have hyk : y.regs k = 0 := by subst hy; wram_simp
  have hI : Inv P₁ P₂ l₁ l₂ x.mem y := by
    refine ⟨by subst hy; wram_simp [hP₁], by subst hy; wram_simp [hP₂], by subst hy; wram_simp,
      by subst hy; wram_simp, by subst hy; wram_simp, by subst hy; wram_simp,
      by subst hy; wram_simp, by subst hy; wram_simp, by subst hy; rfl, by rw [hyk]; omega,
      by rw [hyk]; omega, fun j hj => by rw [hyk] at hj; omega, Or.inl (by subst hy; wram_simp)⟩
  have hμ : μ l₁ y = 2 * l₁.length + 1 := by
    subst hy
    unfold μ
    wram_simp
  obtain ⟨z, hz, hzI, hzc⟩ := ExecWithin.loop_invariant (w := w) (cond := .eq go one)
    (body := scanBody) (Inv P₁ P₂ l₁ l₂ x.mem) (μ l₁) (T := 9)
    (fun y hy hc => scanBody_step h₁ h₂ hfit y hy hc) hI
  rw [hμ] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨hpa, hpb, hsa, hsb, hn1, hn2, hone, hzero, hm, hk1, hk2, hpre, hgo⟩ := hzI
  have hgo0 : ¬z.regs go = 1 := by simpa [Cond.holds_eq, hone] using hzc
  obtain ⟨-, hstop⟩ := hgo.resolve_left hgo0
  obtain ⟨K, hK⟩ : ∃ K, z.regs k = K := ⟨_, rfl⟩
  rw [hK] at hk1 hk2 hpre hstop
  have hpre' : ∀ j (hj : j < K), l₁[j]'(by omega) = l₂[j]'(by omega) := fun j hj => by
    rw [← getD_eq, ← getD_eq]
    exact hpre j hj
  unfold decideCode
  by_cases c1 : K < l₁.length
  · by_cases c2 : K < l₂.length
    · obtain ⟨ha, hb, hne⟩ := hstop c1 c2
      have hne' : l₁[K] ≠ l₂[K] := by
        rw [← getD_eq c1, ← getD_eq c2, ← ha, ← hb]
        exact hne
      have hcode := cmpCode_of_ne c1 c2 hpre' hne'
      by_cases c3 : l₁.getD K 0 < l₂.getD K 0
      · have c3' : l₁[K] < l₂[K] := by rw [← getD_eq c1, ← getD_eq c2]; exact c3
        wram_exec [hK, hn1, hn2, ha, hb, c3]
        refine ⟨?_, by wram_simp [hm], by wram_simp [hpa, hP₁],
          by wram_simp [hpb, hP₂]⟩
        wram_simp
        rw [hcode, ite_eq_left c3']
      · have c3' : ¬l₁[K] < l₂[K] := by rw [← getD_eq c1, ← getD_eq c2]; exact c3
        wram_exec [hK, hn1, hn2, ha, hb, c3]
        refine ⟨?_, by wram_simp [hm], by wram_simp [hpa, hP₁],
          by wram_simp [hpb, hP₂]⟩
        wram_simp
        rw [hcode, ite_eq_right c3']
    · have hcode := cmpCode_of_prefix' (l₁ := l₁) (l₂ := l₂) (by omega)
        (fun j hj => hpre' j (by omega))
      wram_exec [hK, hn1, hn2]
      refine ⟨?_, by wram_simp [hm], by wram_simp [hpa, hP₁], by wram_simp [hpb, hP₂]⟩
      wram_simp
      rw [hcode]
  · by_cases c2 : K < l₂.length
    · have hcode := cmpCode_of_prefix (l₁ := l₁) (l₂ := l₂) (by omega)
        (fun j hj => hpre' j (by omega))
      wram_exec [hK, hn1, hn2]
      refine ⟨?_, by wram_simp [hm], by wram_simp [hpa, hP₁], by wram_simp [hpb, hP₂]⟩
      wram_simp
      rw [hcode]
    · have hcode := cmpCode_of_agree (l₁ := l₁) (l₂ := l₂) (by omega)
        (fun j hj => hpre' j (by omega))
      wram_exec [hK, hn1, hn2]
      refine ⟨?_, by wram_simp [hm], by wram_simp [hpa, hP₁], by wram_simp [hpb, hP₂]⟩
      wram_simp
      rw [hcode]

/-- **Comparison on renamed registers.** `LexCmpW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {l₁ l₂ : List ℕ} {f : ℕ} (h₁ : WordListAt w x.mem (x.regs (g pa)) l₁ f)
    (h₂ : WordListAt w x.mem (x.regs (g pb)) l₂ f) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time l₁.length) ∧
      y.regs (g res) = cmpCode l₁ l₂ ∧ y.mem = x.mem ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁', h₂', h₃', h₄'⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) h₁ h₂ hfit)
  exact ⟨y, hy, h₁', h₂', h₃', h₄', hframe⟩

end LexCmpW

end ShortestVectorLIP.WordRAM.SW19W
