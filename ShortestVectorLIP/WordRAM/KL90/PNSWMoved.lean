import ShortestVectorLIP.WordRAM.KL90.PairW
import ShortestVectorLIP.Algorithm.KL90.Lemma93

/-!
# [KL90] stage W4 on the word RAM: the first moved point

Step 1 of a round of Luks's simplicity test (`Algorithm/KL90/PNSRound.lean`, `pnsRound`) starts at
the first point moved by a generator, `movedPt T = (List.finRange n).find? (fun x => T.any (s x ≠
x))` (`Algorithm/KL90/Lemma93.lean`). This file gives its word-RAM program. No result of the paper is
proved here.

## Level F

The cells `k < n |T|` in point-major order (point `k / |T|`, generator `k % |T|`); `mvB T k` says
that the generator moves the point; `scanMoved T j` is the scan of the first `j` cells keeping the
first moved point (`n` for none). **`scanMoved_eq`**: after all cells it is `movedPt T` (as `x` or
`n`).

## Programs

* `MovedPtW` (16 registers `pT 0, nn 1, res 2, …`): one flattened loop over the cells, as
  `TrivBW`; `res = (movedPt T).elim n Fin.val`; `time n s = 17 s n + 10`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable {n : ℕ}

/-- Cell `k` (point `k / |T|`, generator `k % |T|`) is moved. -/
def mvB (T : List (Equiv.Perm (Fin n))) (k : ℕ) : Bool :=
  if h : k / T.length < n ∧ k % T.length < T.length then
    decide ((T[k % T.length]'h.2) ⟨k / T.length, h.1⟩ ≠ ⟨k / T.length, h.1⟩)
  else false

/-- The scan of the first `j` cells: the first moved point, `n` for none. -/
def scanMoved (T : List (Equiv.Perm (Fin n))) : ℕ → ℕ
  | 0 => n
  | j + 1 => if scanMoved T j = n ∧ mvB T j = true then j / T.length else scanMoved T j

/-- The value of `movedPt` as a word: the point, `n` for none. -/
def movedVal (T : List (Equiv.Perm (Fin n))) : ℕ := (movedPt T).elim n Fin.val

theorem scanMoved_spec (T : List (Equiv.Perm (Fin n))) :
    ∀ j, j ≤ n * T.length →
      (scanMoved T j = n ∧ ∀ k < j, mvB T k = false) ∨
      (scanMoved T j < n ∧ (∃ k < j, mvB T k = true ∧ k / T.length = scanMoved T j) ∧
        ∀ k < j, mvB T k = true → scanMoved T j ≤ k / T.length)
  | 0, _ => Or.inl ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | j + 1, hj => by
    have hL : 0 < T.length := by
      rcases Nat.eq_zero_or_pos T.length with h | h
      · rw [h, Nat.mul_zero] at hj; omega
      · exact h
    have hjn : j / T.length < n := by
      rw [Nat.div_lt_iff_lt_mul hL]; omega
    rcases scanMoved_spec T j (by omega) with ⟨h1, h2⟩ | ⟨h1, ⟨k₀, hk₀, hm₀, he₀⟩, h3⟩
    · by_cases hm : mvB T j = true
      · right
        have e : scanMoved T (j + 1) = j / T.length := by
          simp only [scanMoved, h1, hm, and_self, ite_true]
        rw [e]
        refine ⟨hjn, ⟨j, by omega, hm, rfl⟩, fun k hk hmk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · rw [h2 k hk] at hmk; exact absurd hmk Bool.false_ne_true
        · exact le_rfl
      · left
        have hm' : mvB T j = false := by simpa using hm
        have e : scanMoved T (j + 1) = n := by
          simp [scanMoved, h1, hm']
        refine ⟨e, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h2 k hk
        · simpa using hm
    · right
      have hne : scanMoved T j ≠ n := by omega
      have e : scanMoved T (j + 1) = scanMoved T j := by
        simp only [scanMoved, hne, false_and, ite_false]
      rw [e]
      refine ⟨h1, ⟨k₀, by omega, hm₀, he₀⟩, fun k hk hmk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h3 k hk hmk
      · rw [← he₀]; exact Nat.div_le_div_right (by omega)

/-- The cell of point `x` and generator `i`. -/
theorem mvB_cell (T : List (Equiv.Perm (Fin n))) (x : Fin n) {i : ℕ} (hi : i < T.length) :
    mvB T (x * T.length + i) = decide ((T[i]'hi) x ≠ x) := by
  have hL : 0 < T.length := by omega
  have e1 : (x * T.length + i) / T.length = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi, Nat.zero_add]
  have e2 : (x * T.length + i) % T.length = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  unfold mvB
  rw [dite_eq_left ⟨by rw [e1]; exact x.2, by rw [e2]; exact hi⟩]
  congr 1
  simp only [e1, e2]

/-- **The scan computes the first moved point.** -/
theorem scanMoved_eq (T : List (Equiv.Perm (Fin n))) :
    scanMoved T (n * T.length) = movedVal T := by
  have hpt : ∀ x : Fin n, (T.any fun s => decide (s x ≠ x)) = true ↔
      ∃ i, ∃ hi : i < T.length, mvB T (x * T.length + i) = true := by
    intro x
    rw [List.any_eq_true]
    constructor
    · rintro ⟨s, hs, hsx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      exact ⟨i, hi, by rw [mvB_cell T x hi]; exact hsx⟩
    · rintro ⟨i, hi, h⟩
      rw [mvB_cell T x hi] at h
      exact ⟨_, List.getElem_mem hi, h⟩
  have hk : ∀ k < n * T.length, mvB T k = true →
      ∃ x : Fin n, (x : ℕ) = k / T.length ∧ (T.any fun s => decide (s x ≠ x)) = true := by
    intro k hk hm
    have hL : 0 < T.length := by
      rcases Nat.eq_zero_or_pos T.length with h | h
      · rw [h, Nat.mul_zero] at hk; omega
      · exact h
    have hx : k / T.length < n := by rw [Nat.div_lt_iff_lt_mul hL]; omega
    refine ⟨⟨k / T.length, hx⟩, rfl, (hpt _).2 ⟨k % T.length, Nat.mod_lt _ hL, ?_⟩⟩
    show mvB T (k / T.length * T.length + k % T.length) = true
    rw [Nat.div_add_mod' k T.length]
    exact hm
  have hcell : ∀ (x : Fin n) (i : ℕ), i < T.length → x * T.length + i < n * T.length := by
    intro x i hi
    have := x.2
    calc x * T.length + i < x * T.length + T.length := by omega
      _ = (x + 1) * T.length := by ring
      _ ≤ n * T.length := Nat.mul_le_mul_right _ this
  unfold movedVal movedPt
  rcases scanMoved_spec T (n * T.length) le_rfl with ⟨h1, h2⟩ | ⟨h1, ⟨k₀, hk₀, hm₀, he₀⟩, h3⟩
  · rw [h1]
    have hnone : (List.finRange n).find? (fun x => T.any fun s => decide (s x ≠ x)) = none := by
      rw [List.find?_eq_none]
      intro x _ hx
      obtain ⟨i, hi, h⟩ := (hpt x).1 hx
      rw [h2 _ (hcell x i hi)] at h
      exact Bool.false_ne_true h
    rw [hnone]
    rfl
  · obtain ⟨x₀, hx₀, hp₀⟩ := hk k₀ hk₀ hm₀
    have hsome : (List.finRange n).find? (fun x => T.any fun s => decide (s x ≠ x)) = some x₀ := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨hp₀, x₀, by simp, by simp, fun j hj => ?_⟩
      have hjn : j < n := lt_of_lt_of_le hj (by have := x₀.2; omega)
      rw [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff]
      intro hpj
      obtain ⟨i, hi, h⟩ := (hpt _).1 hpj
      have := h3 _ (hcell _ i hi) h
      have hv : (((List.finRange n)[j]'(by simp; omega) : Fin n) : ℕ) = j := by simp
      have e1 : (((List.finRange n)[j]'(by simp; omega) : Fin n) * T.length + i) / T.length = j := by
        rw [hv, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < T.length),
          Nat.div_eq_of_lt hi, Nat.zero_add]
      rw [e1, ← he₀, ← hx₀] at this
      omega
    rw [hsome, ← he₀, ← hx₀]
    rfl

end LevelF

/-! ### `MovedPtW` -/

namespace MovedPtW

/-- Input: the generators `T` (`PermListAt`; preserved). -/
abbrev pT : Fin 16 := 0
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin 16 := 1
/-- Output: the first moved point, `n` for none. -/
abbrev res : Fin 16 := 2
/-- The number `n |T|` of cells. -/
abbrev len : Fin 16 := 3
/-- Loop index. -/
abbrev kk : Fin 16 := 4
/-- The point `kk / |T|`. -/
abbrev a : Fin 16 := 5
/-- The generator `kk % |T|`. -/
abbrev i : Fin 16 := 6
/-- Value scratch. -/
abbrev t : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- Address scratch. -/
abbrev p : Fin 16 := 9
/-- The number of generators. -/
abbrev ll : Fin 16 := 10

/-- One cell: the image of the point `kk / |T|` under the generator `kk % |T|`; record the point if
it is moved and no point was recorded. -/
def body : Code .standard 16 := ram[
  a ← kk / ll; i ← kk % ll; p ← pT + one; p ← p + i; p ← *p; p ← p + one; p ← p + a; t ← *p;
  if t = a then [ t ← t ] else [ if res = nn then [ res ← a ] else [ t ← t ] ]; kk ← kk + one ]

/-- All cells. -/
def loop : Code .standard 16 := .loop (.lt kk len) body

/-- **The first moved point** (`movedPt`). -/
def program : Code .standard 16 := ram[
  one ← #1; res ← nn; ll ← *pT; len ← ll * nn; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for degree `n` and `s` generators. -/
def time (n s : ℕ) : ℕ := s * n * 17 + 10

/-- The cell read at index `k`. -/
private def cell (m : ℕ → ℕ) (q L k : ℕ) : ℕ := m (m (q + 1 + k % L) + 1 + k / L)

private def Inv {n : ℕ} (T : List (Equiv.Perm (Fin n))) (q K : ℕ) (m : ℕ → ℕ) (j : ℕ)
    (y : Data 16) : Prop :=
  y.regs pT = q ∧ y.regs nn = n ∧ y.regs ll = T.length ∧ y.regs len = K ∧ y.regs one = 1 ∧
    y.mem = m ∧ y.regs res = scanMoved T j

private theorem body_step {w q f n : ℕ} {T : List (Equiv.Perm (Fin n))} {m : ℕ → ℕ}
    (hT : PermListAt w m q T f) (hfit : Fits w (f + n * T.length)) (y : Data 16)
    (hy : Inv T q (n * T.length) m (y.regs kk) y) (hlt : y.regs kk < n * T.length) :
    ∃ z, ExecWithin w body y z 15 ∧ Inv T q (n * T.length) m (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hyq, hyn, hyl, hylen, hy1, hym, hres⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hres hlt ⊢
  have hL : 0 < T.length := by
    rcases Nat.eq_zero_or_pos T.length with h | h
    · rw [h, Nat.mul_zero] at hlt; omega
    · exact h
  have hjn : j / T.length < n := by
    rw [Nat.div_lt_iff_lt_mul hL]; omega
  have hji : j % T.length < T.length := Nat.mod_lt _ hL
  obtain ⟨hTf, hTl, hTe⟩ := hT
  have hP := hTe _ hji
  obtain ⟨hPf, -, hPe⟩ := hP
  obtain ⟨d, hd⟩ : ∃ d, j / T.length = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, j % T.length = e := ⟨_, rfl⟩
  have h1 : Fits w (q + 1) := hfit.of_le (by omega)
  have h2 : Fits w (q + 1 + j % T.length) := hfit.of_le (by omega)
  have h3 : Fits w (m (q + 1 + j % T.length) + 1) := hfit.of_le (by omega)
  have h4 : Fits w (m (q + 1 + j % T.length) + 1 + j / T.length) := hfit.of_le (by omega)
  have h5 : Fits w (j + 1) := hfit.of_le (by omega)
  have hcell : cell m q T.length j = ((T[j % T.length]'hji) ⟨j / T.length, hjn⟩ : ℕ) :=
    hPe ⟨j / T.length, hjn⟩
  have hmv : mvB T j = decide ((T[j % T.length]'hji) ⟨j / T.length, hjn⟩ ≠
      ⟨j / T.length, hjn⟩) := by
    unfold mvB; rw [dite_eq_left ⟨hjn, hji⟩]
  have hscan : scanMoved T (j + 1) =
      if scanMoved T j = n ∧ mvB T j = true then j / T.length else scanMoved T j := rfl
  unfold body
  wram_exec [hyq, hyn, hyl, hy1, hym, hj]
  · -- not moved
    refine ⟨⟨by wram_simp [hyq], by wram_simp [hyn], by wram_simp [hyl], by wram_simp [hylen],
      by wram_simp [hy1], by wram_simp [hym], ?_⟩, by wram_simp⟩
    wram_simp [hres]
    have hc' : cell m q T.length j = j / T.length := hc
    have hmF : mvB T j = false := by
      rw [hmv]; simp only [decide_eq_false_iff_not, not_not]
      exact Fin.ext (hcell.symm.trans hc')
    rw [hscan, hmF]; simp
  · -- moved, none recorded
    refine ⟨⟨by wram_simp [hyq], by wram_simp [hyn], by wram_simp [hyl], by wram_simp [hylen],
      by wram_simp [hy1], by wram_simp [hym], ?_⟩, by wram_simp⟩
    wram_simp
    rename_i hout
    have hc' : ¬cell m q T.length j = j / T.length := hout
    have hmT : mvB T j = true := by
      rw [hmv]; simp only [ne_eq, decide_eq_true_eq]
      intro h; exact hc' (hcell.trans (congrArg Fin.val h))
    have hr : scanMoved T j = n := by rw [← hres]; exact hc
    rw [hscan, hmT, hr]; simp
  · -- moved, recorded already
    refine ⟨⟨by wram_simp [hyq], by wram_simp [hyn], by wram_simp [hyl], by wram_simp [hylen],
      by wram_simp [hy1], by wram_simp [hym], ?_⟩, by wram_simp⟩
    wram_simp [hres]
    have hr : scanMoved T j ≠ n := by rw [← hres]; exact hc
    rw [hscan]; simp [hr]

/-- **The first moved point.** With `T` (`PermListAt`, degree `n`) at `pT` below `f`, `n` in `nn`,
and `f + n |T|` fitting a word, the program sets `res` to the first point moved by a generator
(`movedVal T`: the point of `movedPt T`, `n` for none), within `time n |T|` instructions. Memory and
the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {n f : ℕ} {T : List (Equiv.Perm (Fin n))}
    (hT : PermListAt w x.mem (x.regs pT) T f) (hn : x.regs nn = n)
    (hfit : Fits w (f + n * T.length)) :
    ∃ y, ExecWithin w program x y (time n T.length) ∧ y.regs res = movedVal T ∧
      y.mem = x.mem ∧ y.regs pT = x.regs pT ∧ y.regs nn = n := by
  have hTl := hT.2.1
  have hTf := hT.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfl : Fits w T.length := hfit.of_le (by omega)
  have hfln : Fits w (T.length * n) := hfit.of_le (by rw [Nat.mul_comm]; omega)
  unfold program time
  wram_exec [hTl, hn]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hP : Inv T (x.regs pT) (n * T.length) x.mem (y.regs kk) y := by
    rw [hyk]
    subst hy
    refine ⟨by wram_simp, by wram_simp [hn], by wram_simp [hTl], ?_, by wram_simp, rfl, ?_⟩
    · wram_simp [hTl, hn]; ring
    · wram_simp [hn]; rfl
  obtain ⟨z, hz, ⟨hzq, hzn, -, -, -, hzm, hzres⟩, hzk⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body)
      (Inv T (x.regs pT) (n * T.length) x.mem) (fun y hy => hy.2.2.2.1)
      (body_step hT hfit) (by omega) hP
  rw [hyk] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by rw [Nat.mul_comm n]; omega, ?_, hzm, ?_, ?_⟩
  · rw [hzres, ← scanMoved_eq T]
  · rw [hzq]
  · exact hzn

/-- **The first moved point on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n f : ℕ} {T : List (Equiv.Perm (Fin n))} (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hn : x.regs (gr nn) = n) (hfit : Fits w (f + n * T.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n T.length) ∧
      y.regs (gr res) = movedVal T ∧ y.mem = x.mem ∧ y.regs (gr pT) = x.regs (gr pT) ∧
      y.regs (gr nn) = n ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hT hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end MovedPtW

end ShortestVectorLIP.WordRAM.KL90W
