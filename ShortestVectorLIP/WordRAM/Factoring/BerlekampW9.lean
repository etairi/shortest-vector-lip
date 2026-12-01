import ShortestVectorLIP.WordRAM.Factoring.BerlekampW8

/-!
# Berlekamp's algorithm on the word RAM, IX: a splitting pass

This file continues `BerlekampW8.lean` with a splitting pass of Berlekamp's algorithm
([LLL82, §3], `Factoring/Berlekamp.lean`): `berlekampSplitBy u G = G.flatMap (berlekampSplitOne u)`.

`BerlekampSplitByW.program` writes a table with room for `2 |G|` entries at the frontier and
splits the factors one at a time (`BerlekampSplitOneW.call`): the one or two pieces are appended
to the table (a factor that is not split keeps its storage). Two pointer cells are written per
factor; when there is one piece the second is overwritten later or lies beyond the final length
(`TablePrefix.update_beyond`).

For `|G|` factors and lists of at most `L ≥ |u|` entries the pass costs
`time |G| L p = |G| (BerlekampSplitOneW.time L L p + 23) + 11` instructions and
`alloc |G| L = 2 |G| + 1 + |G| · BerlekampSplitOneW.alloc L L` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

section Tables

variable {p : ℕ}

/-- A table prefix of `L` is one of `L ++ X`. -/
theorem TablePrefix.append {m : ℕ → ℕ} {R N cnt F : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L cnt F) (X : List (List (ZMod p))) :
    TablePrefix m R N (L ++ X) cnt F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [List.length_append]; omega, h2, h3, fun k hk => ?_⟩
  have e : (L ++ X).getD k [] = L.getD k [] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  rw [e]
  exact h4 k hk

/-- Writing a table cell at or beyond the filled prefix keeps it. -/
theorem TablePrefix.update_beyond {m : ℕ → ℕ} {R N cnt F k v : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L cnt F) (hk1 : cnt ≤ k) (hk2 : k < N) :
    TablePrefix (Function.update m (R + 1 + k) v) R N L cnt F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun j hj => ?_⟩
  rw [Function.update_of_ne (by omega)]
  refine ⟨(h4 j hj).1, resListAt_update (h4 j hj).2 ?_⟩
  rcases (h4 j hj).1 with h5 | h5 <;> omega

end Tables

section Split

variable {K : Type*} [Field K] [DecidableEq K]

/-- One split has one or two pieces. -/
theorem length_splitOne_le (u g : List K) : (berlekampSplitOne u g).length ≤ 2 := by
  unfold berlekampSplitOne
  dsimp only
  split_ifs <;> simp

/-- A pass over `i` factors has at most `2 i` pieces. -/
theorem length_splitBy_take_le (u : List K) (G : List (List K)) (i : ℕ) :
    (berlekampSplitBy u (G.take i)).length ≤ 2 * i := by
  induction i with
  | zero => simp [berlekampSplitBy]
  | succ i ih =>
    by_cases hi : i < G.length
    · rw [splitBy_take_succ u G hi, List.length_append]
      have := length_splitOne_le u (G.getD i [])
      omega
    · rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at ih
      omega

end Split

/-! ### Monotonicity of the costs -/

/-- The cost of `GcdFRes` is monotone. -/
theorem gcdF_time_mono {a b L p : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    GcdFRes.time a b p ≤ GcdFRes.time L L p := by
  unfold GcdFRes.time GcdFRes.stepTime
  have hm : max a b ≤ L := max_le ha hb
  have h1 := DivModFRes.time_mono (p := p) (le_refl (max a b)) (le_refl (max a b))
  have h2 := DivModFRes.time_mono (p := p) hm hm
  rw [max_self]
  have h3 : (b + 1) * (DivModFRes.time (max a b) (max a b) p + 12 * max a b + 40 + 2) ≤
      (L + 1) * (DivModFRes.time L L p + 12 * L + 40 + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The allocation of `GcdFRes` is monotone. -/
theorem gcdF_alloc_mono {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    GcdFRes.alloc a b ≤ GcdFRes.alloc L L := by
  unfold GcdFRes.alloc
  have hm : max a b ≤ L := max_le ha hb
  have h2 := DivModFRes.alloc_mono hm hm
  rw [max_self]
  have h3 : (b + 1) * DivModFRes.alloc (max a b) (max a b) ≤ (L + 1) * DivModFRes.alloc L L :=
    Nat.mul_le_mul (by omega) h2
  omega

/-- The cost of one split is monotone. -/
theorem splitOne_time_mono {a b L p : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    BerlekampSplitOneW.time a b p ≤ BerlekampSplitOneW.time L L p := by
  unfold BerlekampSplitOneW.time
  have hm : max a b ≤ L := max_le ha hb
  have h1 := gcdF_time_mono (p := p) ha hb
  have h2 := DivModFRes.time_mono (p := p) hm hm
  rw [max_self]
  have h3 : TrimRes.time (max a b) ≤ TrimRes.time L := by
    unfold TrimRes.time
    omega
  omega

/-- The allocation of one split is monotone. -/
theorem splitOne_alloc_mono {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    BerlekampSplitOneW.alloc a b ≤ BerlekampSplitOneW.alloc L L := by
  unfold BerlekampSplitOneW.alloc
  have hm : max a b ≤ L := max_le ha hb
  have h1 := gcdF_alloc_mono ha hb
  have h2 := DivModFRes.alloc_mono hm hm
  rw [max_self]
  omega

end BerlekampW

namespace BerlekampSplitByW

/-- Input: the factors `G` (preserved). -/
abbrev pG : Fin 121 := 105
/-- Input: the splitting polynomial `u` (a view; preserved). -/
abbrev pu : Fin 121 := 106
/-- Input: the length of `u` (preserved). -/
abbrev lu : Fin 121 := 107
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 121 := 108
/-- Output: the address of the new table. -/
abbrev res : Fin 121 := 109
/-- Constant one. -/
abbrev one : Fin 121 := 110
/-- The number of factors. -/
abbrev nG : Fin 121 := 111
/-- The frontier. -/
abbrev frontier : Fin 121 := 112
/-- The loop index. -/
abbrev ii : Fin 121 := 113
/-- The number of entries written. -/
abbrev cnt : Fin 121 := 114
/-- The pointer to the current factor. -/
abbrev cur : Fin 121 := 115
/-- Its length. -/
abbrev lcur : Fin 121 := 116
/-- The number of pieces of the current factor. -/
abbrev rc : Fin 121 := 117
/-- The address of the first piece. -/
abbrev o1 : Fin 121 := 118
/-- The address of the second piece. -/
abbrev o2 : Fin 121 := 119
/-- Address scratch. -/
abbrev addr : Fin 121 := 120

/-- The bank of `BerlekampSplitOneW`. -/
theorem h105 : 105 ≤ 121 := by norm_num

/-- A register outside the bank of `BerlekampSplitOneW`. -/
theorem nb (j : Fin 121) (hj : 105 ≤ j.val := by decide) : ∀ i, natBank h105 i ≠ j :=
  fun i => natBank_ne h105 hj i

/-- Load the current factor. -/
def load : Code .standard 121 := ram[ addr ← pG + ii; addr ← addr + one; cur ← *addr; lcur ← *cur ]

/-- Append the pieces to the table, and the next factor. -/
def store : Code .standard 121 := ram[
  addr ← res + cnt; addr ← addr + one; *addr ← o1; addr ← addr + one; *addr ← o2;
  cnt ← cnt + rc; ii ← ii + one ]

/-- One factor. -/
def body : Code .standard 121 := ram[
  ⟪load⟫; ⟪BerlekampSplitOneW.call h105 cur lcur pu lu pp frontier rc o1 o2⟫; ⟪store⟫ ]

/-- **A splitting pass** `berlekampSplitBy u G`: the table at the frontier, one `body` per factor,
then the length of the table. -/
def program : Code .standard 121 := ram[
  one ← #1; nG ← *pG;
  res ← frontier; frontier ← frontier + nG; frontier ← frontier + nG; frontier ← frontier + one;
  ii ← #0; cnt ← #0;
  while ii < nG do [ ⟪body⟫ ];
  *res ← cnt ]

/-- The instruction bound for `NG` factors and lists of at most `L` entries. -/
def time (NG L p : ℕ) : ℕ := NG * (BerlekampSplitOneW.time L L p + 23) + 11

/-- The cells allocated. -/
def alloc (NG L : ℕ) : ℕ := 2 * NG + 1 + NG * BerlekampSplitOneW.alloc L L

/-- **Loading the current factor.** -/
theorem load_exec {w : ℕ} (y : Data 121) {PG i P : ℕ} (hpG : y.regs pG = PG)
    (hii : y.regs ii = i) (hone : y.regs one = 1) (hP : y.mem (PG + 1 + i) = P)
    (hfit : Fits w (PG + i + 1)) :
    ∃ z, ExecWithin w load y z 4 ∧ z.regs cur = P ∧ z.regs lcur = y.mem P ∧ z.mem = y.mem ∧
      ∀ r : Fin 121, r ≠ addr → r ≠ cur → r ≠ lcur → z.regs r = y.regs r := by
  have hP' : y.mem (PG + i + 1) = P := by rw [show PG + i + 1 = PG + 1 + i by omega, hP]
  unfold load
  wram_exec [hpG, hii, hone, hP']
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h1 h2 h3 => by wram_simp⟩

/-- **Appending the pieces.** -/
theorem store_exec {w : ℕ} (y : Data 121) {R c i k A B : ℕ} (hres : y.regs res = R)
    (hcnt : y.regs cnt = c) (hone : y.regs one = 1) (hrc : y.regs rc = k) (ho1 : y.regs o1 = A)
    (ho2 : y.regs o2 = B) (hii : y.regs ii = i) (hfit : Fits w (R + c + 2 + k + i)) :
    ∃ z, ExecWithin w store y z 7 ∧ z.regs cnt = c + k ∧ z.regs ii = i + 1 ∧
      z.mem = Function.update (Function.update y.mem (R + 1 + c) A) (R + 1 + (c + 1)) B ∧
      ∀ r : Fin 121, r ≠ addr → r ≠ cnt → r ≠ ii → z.regs r = y.regs r := by
  have h1 : Fits w (R + c + 1) := hfit.of_le (by omega)
  have h2 : Fits w (R + c + 1 + 1) := hfit.of_le (by omega)
  have h3 : Fits w (c + k) := hfit.of_le (by omega)
  have h4 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold store
  wram_exec [hres, hcnt, hone, hrc, ho1, ho2, hii]
  refine ⟨by wram_simp, by wram_simp, ?_, fun r b₁ b₂ b₃ => by wram_simp⟩
  wram_simp
  rw [show R + c + 1 = R + 1 + c by omega, show R + 1 + c + 1 = R + 1 + (c + 1) by omega]

/-- The registers that keep their values through the loop. -/
def Fixed (PG PU LU p R N : ℕ) (y : Data 121) : Prop :=
  y.regs pG = PG ∧ y.regs pu = PU ∧ y.regs lu = LU ∧ y.regs pp = p ∧ y.regs res = R ∧
    y.regs one = 1 ∧ y.regs nG = N

/-- The fixed registers are those numbered `105, …, 111`. -/
theorem Fixed.frame {PG PU LU p R N : ℕ} {y z : Data 121} (h : Fixed PG PU LU p R N y)
    (hz : ∀ r : Fin 121, 105 ≤ r.val → r.val < 112 → z.regs r = y.regs r) :
    Fixed PG PU LU p R N z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(hz pG (by decide) (by decide)).trans h1, (hz pu (by decide) (by decide)).trans h2,
    (hz lu (by decide) (by decide)).trans h3, (hz pp (by decide) (by decide)).trans h4,
    (hz res (by decide) (by decide)).trans h5, (hz one (by decide) (by decide)).trans h6,
    (hz nG (by decide) (by decide)).trans h7⟩

/-- A register numbered below `k` is not a register numbered at least `k`. -/
theorem ne_of_val_lt {r s : Fin 121} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val := by decide) :
    r ≠ s := by
  intro h
  rw [h] at hr
  omega

/-- The loop invariant after `i` factors: the pieces of the first `i` factors are in the table. -/
def Inv {p : ℕ} [Fact p.Prime] (PG PU R E : ℕ) (M₀ : ℕ → ℕ) (G : List (List (ZMod p)))
    (u : List (ZMod p)) (i : ℕ) (y : Data 121) : Prop :=
  Fixed PG PU u.length p R G.length y ∧
    y.regs cnt = (berlekampSplitBy u (G.take i)).length ∧
    R + 2 * G.length + 1 ≤ y.regs frontier ∧
    y.regs frontier ≤ R + 2 * G.length + 1 + i * E ∧ (∀ a < R, y.mem a = M₀ a) ∧
    BerlekampW.TablePrefix y.mem R (2 * G.length) (berlekampSplitBy u (G.take i))
      (berlekampSplitBy u (G.take i)).length (y.regs frontier)

set_option maxHeartbeats 1000000 in
/-- **One factor** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {PG PU R L : ℕ}
    {M₀ : ℕ → ℕ} {G : List (List (ZMod p))} {u : List (ZMod p)}
    (hG : ResListListAt M₀ PG G R) (hGL : ∀ g ∈ G, g.length ≤ L) (hu : ResView M₀ PU u R)
    (huL : u.length ≤ L) (hfit : Fits w (R + alloc G.length L)) (y : Data 121)
    (hy : Inv PG PU R (BerlekampSplitOneW.alloc L L) M₀ G u (y.regs ii) y)
    (hi : y.regs ii < G.length) :
    ∃ z, ExecWithin w body y z (BerlekampSplitOneW.time L L p + 21) ∧
      Inv PG PU R (BerlekampSplitOneW.alloc L L) M₀ G u (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfix, hcnt, hF1, hF2, hM, hT⟩ := hy
  have hfix' := hfix
  obtain ⟨hpG, hpu, hlu, hpp, hres, hone, hnG⟩ := hfix'
  obtain ⟨i, hiv⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hiv] at hi hcnt hF2 hT ⊢
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF1 hF2 hT
  set E := BerlekampSplitOneW.alloc L L with hE
  set P := berlekampSplitBy u (G.take i) with hPdef
  have hallocv : alloc G.length L = 2 * G.length + 1 + G.length * E := rfl
  have hiE : (i + 1) * E ≤ G.length * E := Nat.mul_le_mul_right _ hi
  have hsucc : (i + 1) * E = i * E + E := by ring
  have hPlen : P.length ≤ 2 * i := BerlekampW.length_splitBy_take_le u G i
  have hE1 : 1 ≤ E := by
    rw [hE]
    unfold BerlekampSplitOneW.alloc GcdFRes.alloc
    omega
  have hGE : G.length ≤ G.length * E := Nat.le_mul_of_pos_right _ hE1
  have hRF : R ≤ F := by omega
  have hGf := hG.1
  obtain ⟨Pg, hPg⟩ : ∃ P, M₀ (PG + 1 + i) = P := ⟨_, rfl⟩
  have hrowM : ResListAt M₀ Pg (G.getD i []) R := by
    have := BerlekampW.resListListAt_getD hG hi
    rwa [hPg] at this
  have hrow : ResListAt y.mem Pg (G.getD i []) F :=
    (hrowM.mono_mem fun a ha => hM a ha).mono hRF
  have hPgR : Pg + (G.getD i []).length < R := hrowM.1
  have hgL : (G.getD i []).length ≤ L := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hGL _ (List.getElem_mem hi)
  have huy : ResView y.mem PU u F := (hu.mono_mem fun a ha => hM a ha).mono hRF
  have hTt := BerlekampW.splitOne_time_mono (p := p) hgL huL
  have hTa := BerlekampW.splitOne_alloc_mono hgL huL
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (load_exec y hpG hiv hone (by rw [hM _ (by omega), hPg]) (hfit.of_le (by omega)))
    with y₁ ⟨h₁cur, h₁lcur, h₁m, h₁r⟩
  rw [hrow.2.1] at h₁lcur
  have g₁ : ∀ r : Fin 121, r.val < 115 → y₁.regs r = y.regs r := fun r hr =>
    h₁r r (ne_of_val_lt hr) (ne_of_val_lt hr) (ne_of_val_lt hr)
  refine WP.seq ?_
  wram_call (BerlekampSplitOneW.call_exec h105 (nb lcur) (nb pu) (nb lu) (nb pp) (nb frontier)
    (nb rc) (nb o1) (nb o2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hp y₁ (g := G.getD i []) (u := u) (f := F)
    (by rw [g₁ frontier (by decide), hF]) (by rw [g₁ pp (by decide), hpp])
    (by rw [h₁cur, h₁m]; exact hrow.toView) h₁lcur
    (by rw [g₁ pu (by decide), hpu, h₁m]; exact huy) (by rw [g₁ lu (by decide), hlu])
    (hfit.of_le (by omega)))
    with y₂ ⟨hcase, h₂F1, h₂F2, h₂m, h₂r⟩
  have g₂ : ∀ r : Fin 121, 105 ≤ r.val → r ≠ rc → r ≠ o1 → r ≠ o2 → r ≠ frontier →
      y₂.regs r = y₁.regs r := fun r hr b₁ b₂ b₃ b₄ => h₂r r (nb r hr) b₁ b₂ b₃ b₄
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂] at h₂F1 h₂F2 hcase
  have hTM : BerlekampW.TablePrefix y₂.mem R (2 * G.length) P P.length F₂ :=
    (hT.mono_mem fun a ha => by rw [h₂m a ha, h₁m]).mono h₂F1
  have k₂ : y₂.regs res = R ∧ y₂.regs cnt = P.length ∧ y₂.regs one = 1 ∧ y₂.regs ii = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide) (by decide) (by decide)
      (by decide), g₁ _ (by decide)]
    exacts [hres, hcnt, hone, hiv]
  obtain ⟨k₂res, k₂cnt, k₂one, k₂ii⟩ := k₂
  have hsplitP : berlekampSplitBy u (G.take (i + 1)) = P ++ berlekampSplitOne u (G.getD i []) :=
    BerlekampW.splitBy_take_succ u G hi
  have hc2 : (berlekampSplitOne u (G.getD i [])).length ≤ 2 :=
    BerlekampW.length_splitOne_le u (G.getD i [])
  have hfitS : Fits w (R + P.length + 2 + (berlekampSplitOne u (G.getD i [])).length + i) :=
    hfit.of_le (by omega)
  have hrcv : y₂.regs rc = (berlekampSplitOne u (G.getD i [])).length := by
    rcases hcase with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ <;> rw [h₁, h₂] <;> rfl
  wram_call (store_exec y₂ k₂res k₂cnt k₂one hrcv rfl rfl k₂ii hfitS)
    with z ⟨hzcnt, hzii, hzm, hzr⟩
  have hthru : ∀ r : Fin 121, 105 ≤ r.val → r.val < 112 → z.regs r = y.regs r := by
    intro r hr h2
    rw [hzr r (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2),
      g₂ r hr (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2),
      g₁ r (by omega)]
  have hzF : z.regs frontier = F₂ := by
    rw [hzr frontier (by decide) (by decide) (by decide), hF₂]
  have hmemR : ∀ a < R, z.mem a = M₀ a := fun a ha => by
    rw [hzm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), h₂m a (by omega),
      h₁m, hM a ha]
  have hcnt' : P.length + 1 < 2 * G.length := by omega
  have hTnew : BerlekampW.TablePrefix z.mem R (2 * G.length) (berlekampSplitBy u (G.take (i + 1)))
      (berlekampSplitBy u (G.take (i + 1))).length F₂ := by
    rw [hsplitP, hzm]
    rcases hcase with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    · rw [h₁, h₃, h₁cur, List.length_append, List.length_singleton]
      have hp1 := (hTM.append [G.getD i []]).push (P := Pg)
        (by rw [List.length_append, List.length_singleton]; omega) (by omega)
        (Or.inl (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
          simpa using hPgR))
        (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          exact (hrow.mono_mem fun a ha => by rw [h₂m a ha, h₁m]).mono h₂F1)
      exact hp1.update_beyond (le_refl _) (by omega)
    · rw [h₁]
      have e₀ : (P ++ [gcdF (G.getD i []) u,
          (divModF (G.getD i []) (gcdF (G.getD i []) u)).1]).getD P.length [] =
          gcdF (G.getD i []) u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      have e₁ : (P ++ [gcdF (G.getD i []) u,
          (divModF (G.getD i []) (gcdF (G.getD i []) u)).1]).getD (P.length + 1) [] =
          (divModF (G.getD i []) (gcdF (G.getD i []) u)).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show P.length + 1 - P.length = 1 by omega]
        rfl
      have hp1 := (hTM.append [gcdF (G.getD i []) u,
          (divModF (G.getD i []) (gcdF (G.getD i []) u)).1]).push (P := y₂.regs o1)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega)
        (Or.inr (by omega)) (by rw [e₀]; exact h₄)
      have hp2 := hp1.push (P := y₂.regs o2)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega)
        (Or.inr (by omega)) (by
          rw [e₁]
          exact BerlekampW.resListAt_update h₆ (by omega))
      rw [List.length_append]
      exact hp2
  refine ⟨?_, ⟨hfix.frame hthru, ?_, by rw [hzF]; omega, by rw [hzF]; omega, hmemR, ?_⟩, hzii⟩
  · omega
  · rw [hzcnt, hsplitP, List.length_append]
  · rw [hzF]
    exact hTnew

set_option maxHeartbeats 1000000 in
/-- **A splitting pass on the word RAM.** For factors `G` at `pG` (a list of residue lists below
the frontier `f`), all of at most `L` entries, a view of `u` at `pu` with its length `|u| ≤ L` in
`lu`, and a prime `p < radix w` in `pp`, the program writes `berlekampSplitBy u G` at `f` (a
`ResListListAt`, reusing the factors that are not split), leaves `f` in `res` and moves the
frontier by at most `alloc |G| L`, within `time |G| L p` instructions. Memory below `f` and the
input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 121)
    {G : List (List (ZMod p))} {u : List (ZMod p)} {f L : ℕ}
    (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hG : ResListListAt x.mem (x.regs pG) G f) (hGL : ∀ g ∈ G, g.length ≤ L)
    (hu : ResView x.mem (x.regs pu) u f) (hlu : x.regs lu = u.length) (huL : u.length ≤ L)
    (hfit : Fits w (f + alloc G.length L)) :
    ∃ y, ExecWithin w program x y (time G.length L p) ∧ y.regs res = f ∧
      ResListListAt y.mem f (berlekampSplitBy u G) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc G.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pG = x.regs pG ∧ y.regs pu = x.regs pu ∧
      y.regs lu = u.length ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PG, hPG⟩ : ∃ P, x.regs pG = P := ⟨_, rfl⟩
  obtain ⟨PU, hPU⟩ : ∃ P, x.regs pu = P := ⟨_, rfl⟩
  rw [hPG] at hG ⊢
  rw [hPU] at hu ⊢
  have hnG : x.mem PG = G.length := hG.2.1
  have hallocv : alloc G.length L =
      2 * G.length + 1 + G.length * BerlekampSplitOneW.alloc L L := rfl
  have hf1 : Fits w (f + G.length + G.length + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPG, hf, hnG]
  refine WP.name fun x₀ hx₀ => ?_
  have e₁ : Fixed PG PU u.length p f G.length x₀ := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPG, hPU, hlu, hpp, hf, hnG]
  have e₂ : x₀.regs cnt = 0 := by subst hx₀; wram_simp
  have e₃ : x₀.regs frontier = f + G.length + G.length + 1 := by
    subst hx₀
    wram_simp [hf, hnG]
  have e₄ : x₀.mem = x.mem := by subst hx₀; rfl
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hnil : berlekampSplitBy u (G.take 0) = [] := by simp [berlekampSplitBy]
  have hI : Inv PG PU f (BerlekampSplitOneW.alloc L L) x.mem G u (x₀.regs ii) x₀ := by
    rw [hi₀]
    unfold Inv
    rw [hnil]
    refine ⟨e₁, by rw [e₂]; rfl, by rw [e₃]; omega, by rw [e₃]; omega, fun a _ => by rw [e₄], ?_⟩
    rw [e₃, e₄]
    exact BerlekampW.TablePrefix.empty _ (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nG) (N := G.length)
    (T := BerlekampSplitOneW.time L L p + 21) (body := body)
    (fun i y => Inv PG PU f (BerlekampSplitOneW.alloc L L) x.mem G u i y)
    (fun y hy => hy.1.2.2.2.2.2.2) (fun y hy hi => body_step hp hG hGL hu huL hfit y hy hi)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfix, hcnt, hF1, hF2, hM, hT⟩ := hyI
  obtain ⟨hpG', hpu', hlu', hpp', hres', -, -⟩ := hfix
  rw [List.take_length] at hcnt hT
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF1 hF2 hT
  have ht : G.length * (BerlekampSplitOneW.time L L p + 21 + 2) =
      G.length * (BerlekampSplitOneW.time L L p + 23) := by ring
  wram_exec [hres', hcnt]
  refine ⟨by unfold time; omega, by wram_simp [hres'], ?_, by wram_simp [hFy]; omega,
    by wram_simp [hFy]; omega, fun a ha => ?_, by wram_simp [hpG'], by wram_simp [hpu'],
    by wram_simp [hlu'], by wram_simp [hpp']⟩
  · wram_simp [hFy]
    exact hT.update_len.toResListListAt (Function.update_self _ _ _)
  · wram_simp
    exact hM a ha

/-- Call `BerlekampSplitByW.program` in the bank `0, …, 120` of a file of `m ≥ 121` registers:
copy the arguments from `rG, ru, rlu, rp, rfr`, run, copy the table address to `rres` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 121 ≤ m) (rG ru rlu rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bG := g pG; let bu := g pu; let blu := g lu; let bp := g pp; let bfr := g frontier
  let bres := g res
  ram[ bG ← rG; bu ← ru; blu ← rlu; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling a splitting pass.** `BerlekampSplitByW.exec` through `call`, for caller registers
outside the bank (`rres` may be `rG`): the table of `berlekampSplitBy u G` at the frontier `f`,
its address in `rres`, the new frontier in `rfr`; every register outside the bank other than
`rres` and `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 121 ≤ m) {rG ru rlu rp rfr rres : Fin m}
    (hru : ∀ i, natBank h i ≠ ru) (hrlu : ∀ i, natBank h i ≠ rlu)
    (hrp : ∀ i, natBank h i ≠ rp) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {G : List (List (ZMod p))} {u : List (ZMod p)} {f L : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (hG : ResListListAt x.mem (x.regs rG) G f) (hGL : ∀ g ∈ G, g.length ≤ L)
    (hu : ResView x.mem (x.regs ru) u f) (hlu : x.regs rlu = u.length) (huL : u.length ≤ L)
    (hfit : Fits w (f + alloc G.length L)) :
    ∃ y, ExecWithin w (call h rG ru rlu rp rfr rres) x y (time G.length L p + 7) ∧
      y.regs rres = f ∧ ResListListAt y.mem f (berlekampSplitBy u G) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc G.length L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pG) = x.regs rG := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h pu) = x.regs ru := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h lu) = u.length := by subst hx₁; wram_simp [hlu]
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₅ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (G := G) (u := u) (f := f) (L := L) e₅ e₄
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pG)) G f; rw [em₁, e₁]; exact hG) hGL
    (by show ResView x₁.mem (x₁.regs (natBank h pu)) u f; rw [em₁, e₂]; exact hu) e₃ huL hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hF1, hF2, hmem, -, -, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; exact hlist, by wram_simp; exact hF1,
    by wram_simp; exact hF2, fun a ha => by wram_simp; rw [hmem a ha, em₁],
    fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampSplitByW

end ShortestVectorLIP.WordRAM
