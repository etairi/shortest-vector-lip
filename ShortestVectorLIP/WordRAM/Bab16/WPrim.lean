import ShortestVectorLIP.WordRAM.Bab16.WPrimD

/-!
# [Bab16], route A, stage 2: the code of a primitive

`primCode p` is the word-RAM code of the primitive `p` of graph-iso-lean's cost language
(`WPrimA.lean` – `WPrimD.lean`), and `primCode_spec` its uniform contract: from arguments
represented in `a0`, `a1`, all of whose natural numbers and lengths are below `2 ^ B`, the result
is represented in `accR` within `primTime K B (p.cost xs) = 100 c (B + 1) + K + 200` instructions,
where `c` is the charge of the primitive in the cost language and `K` bounds the literal and the
size of the default value of the result type. No numbered lemma of the paper corresponds to this
file; it serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- The code of a primitive. -/
def primCode : {args : List Ty} → {t : Ty} → Prim args t → Code .standard R
  | _, _, .unit => unitP
  | _, _, .natLit k => natLitP k
  | _, _, .boolLit b => boolLitP b
  | _, _, .add => addP
  | _, _, .sub => subP
  | _, _, .natEq => natEqP
  | _, _, .natLt => natLtP
  | _, _, .not => notP
  | _, _, .and => andP
  | _, _, .or => orP
  | _, _, .pair => pairP
  | _, _, .fst => fstP
  | _, _, .snd => sndP
  | _, _, .none => noneP
  | _, _, .some => someP
  | _, _, .nil => noneP
  | _, _, .cons => consP
  | _, _, .append => appendP
  | _, _, .reverse => reverseP
  | _, _, .length => lengthP
  | _, _, .range => rangeP
  | _, _, .arrayMk => arrayMkP
  | _, _, .arraySize => arraySizeP
  | _, a, .arrayGet => arrayGetP a
  | _, _, .arrayUpdate => arrayUpdateP
  | _, _, .arrayOfList => arrayOfListP
  | _, _, .arrayToList => arrayToListP

/-- The instruction bound of a primitive of charge `c`, with numbers below `2 ^ B` and static
constants at most `K`. -/
def primTime (K B c : ℕ) : ℕ := 100 * c * (B + 1) + K + 200

/-- A number below `2 ^ B` has at most `B` digits. -/
theorem digitLen_le_of_lt_two_pow {w N B : ℕ} (hw : 2 ≤ w) (h : N < 2 ^ B) :
    digitLen w N ≤ B := by
  rw [digitLen_le_iff hw]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_left (by have := one_lt_radix hw; omega) B)

theorem spec_mono {w T T' : ℕ} {c : Code .standard R} {x : Data R} {P : Data R → Prop}
    (h : ∃ y, ExecWithin w c x y T ∧ Grows x y T ∧ P y) (hT : T ≤ T') :
    ∃ y, ExecWithin w c x y T' ∧ Grows x y T' ∧ P y :=
  let ⟨y, hy, hg, hp⟩ := h
  ⟨y, hy.mono hT, hg.mono hT, hp⟩

theorem le_primTime {K B c T : ℕ} (h : T ≤ 100 * c * (B + 1) + K + 200) :
    T ≤ primTime K B c :=
  h

theorem mul_expand (c B : ℕ) : 100 * c * (B + 1) = 100 * (c * B) + 100 * c := by ring

theorem mul_expand' (k B : ℕ) :
    100 * (k + 1) * (B + 1) = 100 * (k * B) + 100 * k + 100 * B + 100 := by ring

/-- **The contract of a primitive.** -/
theorem primCode_spec {w B K : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) :
    ∀ {args : List Ty} {t : Ty} (p : Prim args t) (xs : Args Ty.denote args),
    ArgsRep w x.mem (x.regs frontier) (x.regs a0) (x.regs a1) xs → ArgsBnd B xs →
    primLit p ≤ K → dtime t ≤ K → Fits w (x.regs frontier + primTime K B (p.cost xs)) →
    ∃ y, ExecWithin w (primCode p) x y (primTime K B (p.cost xs)) ∧
      Grows x y (primTime K B (p.cost xs)) ∧
      ValAt w y.mem (y.regs frontier) t (p.eval xs) (y.regs accR)
  | _, _, .unit, .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (unitP_spec) (by omega)
  | _, _, .natLit k, .nil, hr, hb, hl, hd, hf => by
    simp only [primLit] at hl
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (natLitP_spec hw hg (hf.of_le (by omega)) (hf.of_le (by omega))) (by omega)
  | _, _, .boolLit b, .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (boolLitP_spec hw b) (by omega)
  | _, _, .add, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨b₁, b₂, -⟩ := hb
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (addP_spec hw hg h₁ h₂ (digitLen_le_of_lt_two_pow hw b₁)
      (digitLen_le_of_lt_two_pow hw b₂)
      (hf.of_le (by omega))) (by omega)
  | _, _, .sub, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨b₁, b₂, -⟩ := hb
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (subP_spec hw hg h₁ h₂ (digitLen_le_of_lt_two_pow hw b₁)
      (digitLen_le_of_lt_two_pow hw b₂)
      (hf.of_le (by omega))) (by omega)
  | _, _, .natEq, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨b₁, b₂, -⟩ := hb
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (natEqP_spec hw hg h₁ h₂ (digitLen_le_of_lt_two_pow hw b₁)
      (digitLen_le_of_lt_two_pow hw b₂)
      (hf.of_le (by omega))) (by omega)
  | _, _, .natLt, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨b₁, b₂, -⟩ := hb
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (natLtP_spec hw hg h₁ h₂ (digitLen_le_of_lt_two_pow hw b₁)
      (digitLen_le_of_lt_two_pow hw b₂)
      (hf.of_le (by omega))) (by omega)
  | _, _, .not, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (notP_spec hw hg hr) (by omega)
  | _, _, .and, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (andP_spec hw h₁ h₂) (by omega)
  | _, _, .or, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (orP_spec hg h₁ h₂) (by omega)
  | _, _, .pair, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (pairP_spec hg h₁ h₂ (hf.of_le (by omega))) (by omega)
  | _, _, .fst, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (fstP_spec hr) (by omega)
  | _, _, .snd, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (sndP_spec hg hr (hf.of_le (by omega))) (by omega)
  | _, _, .none, .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (noneP_spec hg _ (hf.of_le (by omega))) (by omega)
  | _, _, .some, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (someP_spec hg hr (hf.of_le (by omega))) (by omega)
  | _, _, .nil, .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (nilP_spec hg _ (hf.of_le (by omega))) (by omega)
  | _, _, .cons, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (consP_spec hg h₁ h₂ (hf.of_le (by omega))) (by omega)
  | _, _, .append, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    have e := mul_expand (x₁.length + 1) B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (appendP_spec hg h₁ h₂ (hf.of_le (by omega))) (by omega)
  | _, _, .reverse, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    have e := mul_expand (x₁.length + 1) B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (reverseP_spec hg hr (hf.of_le (by omega))) (by omega)
  | _, _, .length, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    have e := mul_expand (x₁.length + 1) B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (lengthP_spec hw hg hr (hf.of_le (by omega))) (by omega)
  | _, _, .range, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    obtain ⟨b₁, -⟩ := hb
    have e := mul_expand' x₁ B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (rangeP_spec hw hg hr (digitLen_le_of_lt_two_pow hw b₁)
      (hf.of_le (by omega))) (by omega)
  | _, _, .arrayMk, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨b₁, -, -⟩ := hb
    have e := mul_expand' x₁ B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (arrayMkP_spec hw hg h₁ h₂ (digitLen_le_of_lt_two_pow hw b₁)
      (hf.of_le (by omega))) (by omega)
  | _, _, .arraySize, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (arraySizeP_spec hw hg hr (hf.of_le (by omega))) (by omega)
  | _, _, .arrayGet, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨-, b₂, -⟩ := hb
    simp only [Prim.cost] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (arrayGetP_spec hw hg h₁ h₂ (digitLen_le_of_lt_two_pow hw b₂)
      (hf.of_le (by omega))) (by omega)
  | _, _, .arrayUpdate, .cons x₁ (.cons x₂ .nil), hr, hb, hl, hd, hf => by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨-, b₂, -⟩ := hb
    have e := mul_expand (x₁.size + x₂.length + 1) B
    have e' : (x₁.size + x₂.length + 1) * B = x₁.size * B + x₂.length * B + B := by ring
    have e'' : x₂.length * (13 * B + 62) = 13 * (x₂.length * B) + 62 * x₂.length := by ring
    have hD : ∀ wr ∈ x₂, digitLen w wr.1 ≤ B := fun wr hwr =>
      digitLen_le_of_lt_two_pow hw (b₂.2 wr hwr).1
    simp only [Prim.cost, Args.head, Args.tail] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (arrayUpdateP_spec hw hg h₁ h₂ hD (hf.of_le (by omega))) (by omega)
  | _, _, .arrayOfList, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    have e := mul_expand (x₁.length + 1) B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (arrayOfListP_spec hg hr (hf.of_le (by omega))) (by omega)
  | _, _, .arrayToList, .cons x₁ .nil, hr, hb, hl, hd, hf => by
    have e := mul_expand (x₁.size + 1) B
    simp only [Prim.cost, Args.head] at hf ⊢
    unfold primTime at hf ⊢
    exact spec_mono (arrayToListP_spec hg hr (hf.of_le (by omega))) (by omega)

end ShortestVectorLIP.WordRAM.Bab16
