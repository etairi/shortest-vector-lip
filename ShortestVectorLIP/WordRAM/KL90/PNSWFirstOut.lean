import ShortestVectorLIP.WordRAM.KL90.PNSWCodes

/-!
# [KL90] stage W4 on the word RAM: the loops of Steps 4–6 (first decisive outcome)

Steps 4–6 of a round of Luks's simplicity test (`Algorithm/KL90/PNSRound.lean`) run TEST_ACTION on
the entries of a list and return the first outcome other than `pass` (`firstOut`,
`Algorithm/KL90/PNSTest.lean`). This file gives the Level-F recursion of `firstOut` along prefixes
and a generic word-RAM loop: a counting loop over the indices `j < |l|` that runs a candidate code
(computing `fo l[j]` as `TestOutAt`) until the first decisive outcome, and then only counts. No
result of the paper is proved here.

## Level F

* `firstOut_append_of_pass`, `firstOut_append_of_ne`, `firstOut_singleton`;
  `firstOut_take_succ_of_pass`, `firstOut_take_succ_of_ne`.

## Program

* `FoLoopW.loop cand idx lim done tag zero one`: `.loop (.lt idx lim)` of
  `if done = zero then [cand; done ← [tag ≠ 0]] else [done ← one]; idx ← idx + one`.
  **`FoLoopW.exec`**: from `idx = 0`, `done = 0`, `tag = 0`, for a candidate code computing
  `fo l[j]` (`TestOutAt`) within `Tc` instructions and allocating at most `Tc` cells from every
  state satisfying an invariant `Q` (kept by every run) and a readiness predicate `Rd` (kept by a
  run with outcome `pass`), the loop computes `firstOut fo l` (`TestOutAt`) within
  `|l| (Tc + 8) + 2` instructions, allocating at most `|l| Tc` cells.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable {k : ℕ} {α : Type*} (fo : α → TestOut k)

theorem firstOut_append_of_pass : ∀ (A B : List α), firstOut fo A = .pass →
    firstOut fo (A ++ B) = firstOut fo B
  | [], _, _ => rfl
  | a :: A, B, h => by
    rw [List.cons_append]
    rw [firstOut.eq_2] at h ⊢
    cases hfa : fo a with
    | pass => rw [hfa] at h; exact firstOut_append_of_pass A B h
    | normal N => rw [hfa] at h; exact absurd h (by simp)
    | smaller k' U => rw [hfa] at h; exact absurd h (by simp)

theorem firstOut_append_of_ne : ∀ (A B : List α), firstOut fo A ≠ .pass →
    firstOut fo (A ++ B) = firstOut fo A
  | [], _, h => absurd rfl h
  | a :: A, B, h => by
    rw [List.cons_append]
    rw [firstOut.eq_2] at h ⊢
    rw [firstOut.eq_2]
    cases hfa : fo a with
    | pass => rw [hfa] at h; exact firstOut_append_of_ne A B h
    | normal N => rfl
    | smaller k' U => rfl

theorem firstOut_singleton (a : α) : firstOut fo [a] = fo a := by
  unfold firstOut
  cases fo a <;> rfl

theorem firstOut_take_succ_of_pass (l : List α) {j : ℕ} (hj : j < l.length)
    (h : firstOut fo (l.take j) = .pass) : firstOut fo (l.take (j + 1)) = fo l[j] := by
  rw [List.take_succ_eq_append_getElem hj, firstOut_append_of_pass fo _ _ h, firstOut_singleton]

theorem firstOut_take_succ_of_ne (l : List α) {j : ℕ} (hj : j < l.length)
    (h : firstOut fo (l.take j) ≠ .pass) :
    firstOut fo (l.take (j + 1)) = firstOut fo (l.take j) := by
  rw [List.take_succ_eq_append_getElem hj, firstOut_append_of_ne fo _ _ h]

end LevelF

/-! ### The loop -/

namespace FoLoopW

variable {r : ℕ}

/-- One index: the candidate code while no decisive outcome was found, then the counter. -/
def body (cand : Code .standard r) (idx done tag zero one : Fin r) : Code .standard r := ram[
  if done = zero then [ ⟪cand⟫; if tag = zero then [ done ← zero ] else [ done ← one ] ]
  else [ done ← one ];
  idx ← idx + one ]

/-- **The loop of a step**: all indices below `lim`. -/
def loop (cand : Code .standard r) (idx lim done tag zero one : Fin r) : Code .standard r :=
  .loop (.lt idx lim) (body cand idx done tag zero one)

section Exec

variable {cand : Code .standard r} {idx lim done tag deg res frontier zero one : Fin r} {w : ℕ}
  {k : ℕ} {α : Type*} {fo : α → TestOut k} {l : List α} {Q Rd : Data r → Prop} {Tc F₀ : ℕ}

/-- The invariant after `j` indices. -/
private def Inv (lim done tag deg res frontier zero one : Fin r) (w : ℕ)
    {k : ℕ} {α : Type*} (fo : α → TestOut k) (l : List α) (Q Rd : Data r → Prop) (Tc F₀ : ℕ)
    (j : ℕ) (y : Data r) : Prop :=
  y.regs lim = l.length ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧ Q y ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + j * Tc ∧
    TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (firstOut fo (l.take j))
      (y.regs frontier) ∧
    (firstOut fo (l.take j) = .pass → y.regs done = 0 ∧ Rd y) ∧
    (firstOut fo (l.take j) ≠ .pass → y.regs done = 1)

/-- A non-`pass` outcome in registers has a nonzero tag. -/
private theorem tag_ne_zero_of_ne_pass {mem : ℕ → ℕ} {tg dg p f : ℕ} {o : TestOut k}
    (h : TestOutAt w mem tg dg p o f) (ho : o ≠ .pass) : tg ≠ 0 := by
  cases o with
  | pass => exact absurd rfl ho
  | normal N => rw [h.1]; omega
  | smaller k' U => rw [h.1]; omega

/-- Moving the outcome to a state with the same memory and output registers. -/
private theorem testOutAt_transfer {y z : Data r} {o : TestOut k} (hm : z.mem = y.mem)
    (h1 : z.regs tag = y.regs tag) (h2 : z.regs deg = y.regs deg) (h3 : z.regs res = y.regs res)
    (h4 : z.regs frontier = y.regs frontier)
    (h : TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) o (y.regs frontier)) :
    TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res) o (z.regs frontier) := by
  rw [hm, h1, h2, h3, h4]; exact h

set_option maxHeartbeats 4000000 in
/-- **The loop of a step.** -/
theorem exec (hd : [idx, done, lim, tag, deg, res, frontier, zero, one].Nodup)
    (hQ : ∀ y z : Data r, Q y → z.mem = y.mem →
      (∀ q, q ≠ idx → q ≠ done → z.regs q = y.regs q) → Q z)
    (hRd : ∀ y z : Data r, Rd y → z.mem = y.mem →
      (∀ q, q ≠ idx → q ≠ done → z.regs q = y.regs q) → Rd z)
    (hL : Fits w l.length)
    (hcand : ∀ (j : ℕ) (hj : j < l.length) (y : Data r), Q y → Rd y → y.regs idx = j →
      y.regs lim = l.length → y.regs done = 0 → y.regs zero = 0 → y.regs one = 1 →
      F₀ ≤ y.regs frontier → y.regs frontier ≤ F₀ + j * Tc →
      ∃ z, ExecWithin w cand y z Tc ∧ Q z ∧
        TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res) (fo l[j]) (z.regs frontier) ∧
        (fo l[j] = .pass → Rd z) ∧
        y.regs frontier ≤ z.regs frontier ∧ z.regs frontier ≤ y.regs frontier + Tc ∧
        z.regs idx = j ∧ z.regs lim = l.length ∧ z.regs done = 0 ∧ z.regs zero = 0 ∧
        z.regs one = 1)
    (x : Data r) (hx : Q x) (hxr : Rd x) (hidx : x.regs idx = 0) (hlim : x.regs lim = l.length)
    (hdone : x.regs done = 0) (htag : x.regs tag = 0) (hzero : x.regs zero = 0)
    (hone : x.regs one = 1) (hF : x.regs frontier = F₀) :
    ∃ y, ExecWithin w (loop cand idx lim done tag zero one) x y (l.length * (Tc + 8) + 2) ∧
      Q y ∧
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (firstOut fo l) (y.regs frontier) ∧
      F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + l.length * Tc := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7, i8⟩, ⟨d1, d2, d3, d4, d5, d6, d7⟩, ⟨l1, l2, l3, l4, l5, l6⟩,
    ⟨t1, t2, t3, t4, t5⟩, ⟨g1, g2, g3, g4⟩, ⟨r1, r2, r3⟩, ⟨f1, f2⟩, z1⟩ := hd
  have hstep : ∀ y : Data r,
      Inv lim done tag deg res frontier zero one w fo l Q Rd Tc F₀ (y.regs idx) y →
      y.regs idx < l.length →
      ∃ z, ExecWithin w (body cand idx done tag zero one) y z (Tc + 6) ∧
        Inv lim done tag deg res frontier zero one w fo l Q Rd Tc F₀ (y.regs idx + 1) z ∧
        z.regs idx = y.regs idx + 1 := by
    intro y hy hlt
    obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
    rw [hj] at hy hlt ⊢
    obtain ⟨hlim₁, hzero₁, hone₁, hQ₁, hlo₁, hhi₁, hout₁, hpass₁, hne₁⟩ := hy
    have fj : Fits w (j + 1) := hL.of_le (by omega)
    by_cases hp : firstOut fo (l.take j) = .pass
    · obtain ⟨hdone₁, hRd₁⟩ := hpass₁ hp
      obtain ⟨z, hz, hQz, houtz, hRdz, hloz, hhiz, hidxz, hlimz, hdonez, hzeroz, honez⟩ :=
        hcand j hlt y hQ₁ hRd₁ hj hlim₁ hdone₁ hzero₁ hone₁ hlo₁ hhi₁
      have htake := firstOut_take_succ_of_pass fo l hlt hp
      unfold body
      refine WP.exists_execWithin ?_
      wram_exec [hdone₁, hzero₁]
      refine WP.of_execWithin hz ?_
      cases hfo : fo l[j] with
      | pass =>
        rw [hfo] at houtz
        have htg : z.regs tag = 0 := houtz
        wram_exec [htg, hzeroz, hidxz, honez]
        refine ⟨⟨by wram_simp [hlimz], by wram_simp [hzeroz], by wram_simp [honez], ?_, ?_, ?_,
          ?_, fun _ => ⟨by wram_simp [hzeroz], ?_⟩, fun h => absurd (htake.trans hfo) h⟩,
          by wram_simp⟩
        · exact hQ z _ hQz (by wram_simp) fun q e1 e2 => by wram_simp
        · wram_simp; omega
        · wram_simp
          rw [Nat.succ_mul]; omega
        · rw [htake, hfo]; wram_simp; exact htg
        · exact hRd z _ (hRdz hfo) (by wram_simp) fun q e1 e2 => by wram_simp
      | normal N =>
        rw [hfo] at houtz
        have htg : z.regs tag = 1 := houtz.1
        wram_exec [htg, hzeroz, hidxz, honez]
        refine ⟨⟨by wram_simp [hlimz], by wram_simp [hzeroz], by wram_simp [honez], ?_, ?_, ?_,
          ?_, fun h => absurd (htake.symm.trans h) (by rw [hfo]; simp), fun _ => by
            wram_simp [honez]⟩, by wram_simp⟩
        · exact hQ z _ hQz (by wram_simp) fun q e1 e2 => by wram_simp
        · wram_simp; omega
        · wram_simp
          rw [Nat.succ_mul]; omega
        · rw [htake, hfo]
          exact testOutAt_transfer (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
            (by wram_simp) houtz
      | smaller k' U =>
        rw [hfo] at houtz
        have htg : z.regs tag = 2 := houtz.1
        wram_exec [htg, hzeroz, hidxz, honez]
        refine ⟨⟨by wram_simp [hlimz], by wram_simp [hzeroz], by wram_simp [honez], ?_, ?_, ?_,
          ?_, fun h => absurd (htake.symm.trans h) (by rw [hfo]; simp), fun _ => by
            wram_simp [honez]⟩, by wram_simp⟩
        · exact hQ z _ hQz (by wram_simp) fun q e1 e2 => by wram_simp
        · wram_simp; omega
        · wram_simp
          rw [Nat.succ_mul]; omega
        · rw [htake, hfo]
          exact testOutAt_transfer (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
            (by wram_simp) houtz
    · have hdone₁ : y.regs done = 1 := hne₁ hp
      have htake := firstOut_take_succ_of_ne fo l hlt hp
      unfold body
      refine WP.exists_execWithin ?_
      wram_exec [hdone₁, hzero₁, hj, hone₁]
      refine ⟨⟨by wram_simp [hlim₁], by wram_simp [hzero₁], by wram_simp [hone₁], ?_, ?_, ?_,
        ?_, fun h => absurd (htake.symm.trans h) hp, fun _ => by wram_simp [hone₁]⟩,
        by wram_simp⟩
      · exact hQ y _ hQ₁ (by wram_simp) fun q e1 e2 => by wram_simp
      · wram_simp; omega
      · wram_simp
        rw [Nat.succ_mul]; omega
      · rw [htake]
        exact testOutAt_transfer (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
          (by wram_simp) hout₁
  have hI : Inv lim done tag deg res frontier zero one w fo l Q Rd Tc F₀ (x.regs idx) x := by
    rw [hidx]
    refine ⟨hlim, hzero, hone, hx, by omega, by omega, ?_, fun _ => ⟨hdone, hxr⟩,
      fun h => absurd rfl h⟩
    show x.regs tag = 0
    exact htag
  obtain ⟨y, hy, ⟨-, -, -, hQy, hloy, hhiy, houty, -, -⟩, -⟩ :=
    ExecWithin.loop_count (index := idx) (limit := lim)
      (body := body cand idx done tag zero one)
      (Inv lim done tag deg res frontier zero one w fo l Q Rd Tc F₀)
      (fun y hy => hy.1) hstep (by omega) hI
  rw [hidx, Nat.sub_zero, List.take_length] at *
  exact ⟨y, hy, hQy, houty, hloy, hhiy⟩

end Exec

end FoLoopW

/-! ### Calling a TEST_ACTION code in a bank -/

namespace TestCallW

open PairStabW

variable {X : ℕ → Type} [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)] {R : PtRep X}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {O : MembershipOracle}

/-- **A call of a TEST_ACTION code** in the bank `g`: the inputs copied from the registers `iS`,
`ic`, `ix`, `inn`, `ithr`, `ifl`, `ibeta`, `ihalf`, `ifr`, then the code. -/
def code (A : TestActCode O R RC rel) {r : ℕ} (g : Fin A.r → Fin r)
    (iS ic ix inn ithr ifl ibeta ihalf ifr : Fin r) : Code .standard r :=
  .seq (.op (.copy (g A.pS) iS)) <|
  .seq (.op (.copy (g A.pc) ic)) <|
  .seq (.op (.copy (g A.px) ix)) <|
  .seq (.op (.copy (g A.nn) inn)) <|
  .seq (.op (.copy (g A.thr) ithr)) <|
  .seq (.op (.copy (g A.fl) ifl)) <|
  .seq (.op (.copy (g A.beta) ibeta)) <|
  .seq (.op (.copy (g A.half) ihalf)) <|
  .seq (.op (.copy (g A.frontier) ifr)) <|
  A.code.rename g

set_option maxHeartbeats 8000000 in
/-- **The call of a TEST_ACTION code**: the outcome of `testAction O h (rel c) S x₀ u` and the
images of the generators in the bank's output registers, within the code's bound plus `9`. -/
theorem exec (A : TestActCode O R RC rel) {r : ℕ} {g : Fin A.r → Fin r} (hg : g.Injective)
    {iS ic ix inn ithr ifl ibeta ihalf ifr : Fin r}
    (hsrc : ∀ j, g j ≠ iS ∧ g j ≠ ic ∧ g j ≠ ix ∧ g j ≠ inn ∧ g j ≠ ithr ∧ g j ≠ ifl ∧
      g j ≠ ibeta ∧ g j ≠ ihalf ∧ g j ≠ ifr)
    {w : ℕ} (hw : 2 ≤ w) (x : Data r) {N f h u : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N}
    {x₀ : X N} (hbeta : x.regs ibeta = radix w) (hhalf : x.regs ihalf = w / 2)
    (hf : x.regs ifr = f) (hnn : x.regs inn = N) (hthr : x.regs ithr = h) (hfl : x.regs ifl = u)
    (hS : PermListAt w x.mem (x.regs iS) S f) (hc : RC.At w x.mem (x.regs ic) c f)
    (hx : R.At w x.mem (x.regs ix) x₀ f)
    (hfit : Fits w (f + A.time N S.length (RC.size c) (R.size x₀) u)) :
    ∃ y, ExecWithin w (code A g iS ic ix inn ithr ifl ibeta ihalf ifr) x y
        (A.time N S.length (RC.size c) (R.size x₀) u + 9) ∧
      TestOutAt w y.mem (y.regs (g A.tag)) (y.regs (g A.deg)) (y.regs (g A.res))
        (testAction O h (rel c) S x₀ u) (y.regs (g A.frontier)) ∧
      PrimImgAt w y.mem (y.regs (g A.g2)) (y.regs (g A.deg)) (y.regs (g A.img)) (rel c) S x₀ u
        (y.regs (g A.frontier)) ∧
      f ≤ y.regs (g A.frontier) ∧
      y.regs (g A.frontier) ≤ f + A.time N S.length (RC.size c) (R.size x₀) u ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q, (∀ j, g j ≠ q) → y.regs q = x.regs q := by
  have hrn := A.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hrn
  obtain ⟨⟨e0_1, e0_2, e0_3, e0_4, e0_5, e0_6, e0_7, e0_8, e0_9, e0_10, e0_11, e0_12, e0_13⟩,
    ⟨e1_2, e1_3, e1_4, e1_5, e1_6, e1_7, e1_8, e1_9, e1_10, e1_11, e1_12, e1_13⟩,
    ⟨e2_3, e2_4, e2_5, e2_6, e2_7, e2_8, e2_9, e2_10, e2_11, e2_12, e2_13⟩,
    ⟨e3_4, e3_5, e3_6, e3_7, e3_8, e3_9, e3_10, e3_11, e3_12, e3_13⟩,
    ⟨e4_5, e4_6, e4_7, e4_8, e4_9, e4_10, e4_11, e4_12, e4_13⟩,
    ⟨e5_6, e5_7, e5_8, e5_9, e5_10, e5_11, e5_12, e5_13⟩,
    ⟨e6_7, e6_8, e6_9, e6_10, e6_11, e6_12, e6_13⟩,
    ⟨e7_8, e7_9, e7_10, e7_11, e7_12, e7_13⟩,
    ⟨e8_9, e8_10, e8_11, e8_12, e8_13⟩,
    ⟨e9_10, e9_11, e9_12, e9_13⟩,
    ⟨e10_11, e10_12, e10_13⟩,
    ⟨e11_12, e11_13⟩,
    e12_13⟩ := hrn
  have d01 : g A.pS ≠ g A.pc := fun e => e0_1 (hg e)
  have d02 : g A.pS ≠ g A.px := fun e => e0_2 (hg e)
  have d03 : g A.pS ≠ g A.nn := fun e => e0_3 (hg e)
  have d04 : g A.pS ≠ g A.thr := fun e => e0_4 (hg e)
  have d05 : g A.pS ≠ g A.fl := fun e => e0_5 (hg e)
  have d06 : g A.pS ≠ g A.beta := fun e => e0_6 (hg e)
  have d07 : g A.pS ≠ g A.half := fun e => e0_7 (hg e)
  have d08 : g A.pS ≠ g A.frontier := fun e => e0_8 (hg e)
  have d12 : g A.pc ≠ g A.px := fun e => e1_2 (hg e)
  have d13 : g A.pc ≠ g A.nn := fun e => e1_3 (hg e)
  have d14 : g A.pc ≠ g A.thr := fun e => e1_4 (hg e)
  have d15 : g A.pc ≠ g A.fl := fun e => e1_5 (hg e)
  have d16 : g A.pc ≠ g A.beta := fun e => e1_6 (hg e)
  have d17 : g A.pc ≠ g A.half := fun e => e1_7 (hg e)
  have d18 : g A.pc ≠ g A.frontier := fun e => e1_8 (hg e)
  have d23 : g A.px ≠ g A.nn := fun e => e2_3 (hg e)
  have d24 : g A.px ≠ g A.thr := fun e => e2_4 (hg e)
  have d25 : g A.px ≠ g A.fl := fun e => e2_5 (hg e)
  have d26 : g A.px ≠ g A.beta := fun e => e2_6 (hg e)
  have d27 : g A.px ≠ g A.half := fun e => e2_7 (hg e)
  have d28 : g A.px ≠ g A.frontier := fun e => e2_8 (hg e)
  have d34 : g A.nn ≠ g A.thr := fun e => e3_4 (hg e)
  have d35 : g A.nn ≠ g A.fl := fun e => e3_5 (hg e)
  have d36 : g A.nn ≠ g A.beta := fun e => e3_6 (hg e)
  have d37 : g A.nn ≠ g A.half := fun e => e3_7 (hg e)
  have d38 : g A.nn ≠ g A.frontier := fun e => e3_8 (hg e)
  have d45 : g A.thr ≠ g A.fl := fun e => e4_5 (hg e)
  have d46 : g A.thr ≠ g A.beta := fun e => e4_6 (hg e)
  have d47 : g A.thr ≠ g A.half := fun e => e4_7 (hg e)
  have d48 : g A.thr ≠ g A.frontier := fun e => e4_8 (hg e)
  have d56 : g A.fl ≠ g A.beta := fun e => e5_6 (hg e)
  have d57 : g A.fl ≠ g A.half := fun e => e5_7 (hg e)
  have d58 : g A.fl ≠ g A.frontier := fun e => e5_8 (hg e)
  have d67 : g A.beta ≠ g A.half := fun e => e6_7 (hg e)
  have d68 : g A.beta ≠ g A.frontier := fun e => e6_8 (hg e)
  have d78 : g A.half ≠ g A.frontier := fun e => e7_8 (hg e)
  obtain ⟨s00, s01, s02, s03, s04, s05, s06, s07, s08⟩ :=
    hsrc A.pS
  obtain ⟨s10, s11, s12, s13, s14, s15, s16, s17, s18⟩ :=
    hsrc A.pc
  obtain ⟨s20, s21, s22, s23, s24, s25, s26, s27, s28⟩ :=
    hsrc A.px
  obtain ⟨s30, s31, s32, s33, s34, s35, s36, s37, s38⟩ :=
    hsrc A.nn
  obtain ⟨s40, s41, s42, s43, s44, s45, s46, s47, s48⟩ :=
    hsrc A.thr
  obtain ⟨s50, s51, s52, s53, s54, s55, s56, s57, s58⟩ :=
    hsrc A.fl
  obtain ⟨s60, s61, s62, s63, s64, s65, s66, s67, s68⟩ :=
    hsrc A.beta
  obtain ⟨s70, s71, s72, s73, s74, s75, s76, s77, s78⟩ :=
    hsrc A.half
  obtain ⟨s80, s81, s82, s83, s84, s85, s86, s87, s88⟩ :=
    hsrc A.frontier
  unfold code
  refine WP.exists_execWithin ?_
  wram_exec []
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have k₁ : ∀ q, (∀ j, g j ≠ q) → y₁.regs q = x.regs q := by
    intro q hq
    have := hq A.pS; have := hq A.pc; have := hq A.px; have := hq A.nn; have := hq A.thr
    have := hq A.fl; have := hq A.beta; have := hq A.half; have := hq A.frontier
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨hto, hpi⟩, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    A.exec_rename hg y₁ hw (h := h) (u := u) (c := c) (x₀ := x₀) (S := S)
      (by subst hy₁; wram_simp [hbeta])
      (by subst hy₁; wram_simp [hhalf])
      (by subst hy₁; wram_simp [hf])
      (by subst hy₁; wram_simp [hnn])
      (by subst hy₁; wram_simp [hthr])
      (by subst hy₁; wram_simp [hfl])
      (by rw [em₁]; subst hy₁; wram_simp; exact hS)
      (by rw [em₁]; subst hy₁; wram_simp; exact hc)
      (by rw [em₁]; subst hy₁; wram_simp; exact hx)
      hfit
  refine WP.of_execWithin hy₂ ⟨by omega, hto, hpi, hlo₂, hhi₂, fun a ha => by rw [hmem₂ a ha, em₁],
    fun q hq => by rw [hframe₂ q hq, k₁ q hq]⟩

end TestCallW

end ShortestVectorLIP.WordRAM.KL90W
