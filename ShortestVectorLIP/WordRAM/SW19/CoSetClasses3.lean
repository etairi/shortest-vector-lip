import ShortestVectorLIP.WordRAM.SW19.CoSetClasses2

/-!
# [SW19] on the word RAM: classes of entries by word-list keys, part 3 (M9, W5)

The bundles of a list of entries (`bundles`, `Algorithm/SW19/Classes.lean`): the classes of the
distinct keys in the order of `List.dedup` (the last occurrence of each key counts). It proves no
numbered statement of [SW19] or of the paper. Shared by CL_Set (W5) and CL_Hyper (W4).

## Level F

* `dedup_drop_eq`: `List.dedup` as a forward scan: the key at `i` is kept iff it does not occur
  after `i`.

## Programs

* `CoSet.RepTestW` (40 registers; `LexCmpW` in the bank `0, …, 15`; `pk 16`, `pi 17`, `flag 18`):
  the flag `1` if the key `ks[i]` does not occur after `i`, `0` otherwise (one comparison per later
  key); memory unchanged.
* `CoSet.RepW` (64 registers; `RepTestW` in the bank `0, …, 39`; `pk 40`, `frontier 41`, `res 42`):
  the array of pointers to the keys of `ks.dedup` (a count pass, then a write pass).
* `CoSet.BundlesW` (80 registers; `RepW` and `ClassBlocksW` in the bank `0, …, 63`; `pe 64`,
  `pk 65`, `frontier 66`, `res 67`): `RepW`, then `ClassBlocksW`; by `bundles_zip_eq` the result is
  `(bundles Prod.snd (es.zip ks)).map (List.map Prod.fst)`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

namespace CoSet

/-! ### Level F: deduplication as a forward scan -/

section Dedup

variable {α : Type*} [DecidableEq α]

/-- **One step of the forward scan of `List.dedup`**: the entry at `i` is kept iff it does not
occur later. -/
theorem dedup_drop_eq (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.drop i).dedup =
      if l[i] ∈ l.drop (i + 1) then (l.drop (i + 1)).dedup else l[i] :: (l.drop (i + 1)).dedup := by
  rw [List.drop_eq_getElem_cons hi]
  split_ifs with h
  · exact List.dedup_cons_of_mem h
  · exact List.dedup_cons_of_notMem h

omit [DecidableEq α] in
/-- The later entries after one more step of the scan. -/
theorem drop_take_succ (l : List α) {i j : ℕ} (hij : i + 1 ≤ j) (hj : j < l.length) :
    (l.take (j + 1)).drop (i + 1) = (l.take j).drop (i + 1) ++ [l[j]] := by
  rw [List.take_succ_eq_append_getElem hj,
    List.drop_append_of_le_length (by rw [List.length_take]; omega)]

end Dedup

/-! ### `RepTestW`: is the key at `i` the last of its value? -/

namespace RepTestW

/-- Bank register: `LexCmpW.pa`. -/
abbrev cPa : Fin 40 := 0
/-- Bank register: `LexCmpW.pb`. -/
abbrev cPb : Fin 40 := 1
/-- Bank register: `LexCmpW.res`. -/
abbrev cRes : Fin 40 := 2
/-- Input: the keys (`WordListListAt`; kept). -/
abbrev pk : Fin 40 := 16
/-- Input: the index `i` (kept). -/
abbrev pi : Fin 40 := 17
/-- Output: `1` iff `ks[i]` does not occur after `i`. -/
abbrev flag : Fin 40 := 18
/-- The number of keys. -/
abbrev n : Fin 40 := 19
/-- The index of the scan. -/
abbrev jx : Fin 40 := 20
/-- Address scratch. -/
abbrev addr : Fin 40 := 21
/-- Constant one. -/
abbrev one : Fin 40 := 22
/-- Constant zero. -/
abbrev zero : Fin 40 := 23
/-- The pointer to `ks[i]`. -/
abbrev ki : Fin 40 := 24
/-- Value scratch. -/
abbrev u : Fin 40 := 25

/-- `LexCmpW` in its bank. -/
def lexCode : Code .standard 40 := LexCmpW.program.rename (natBank (k := 16) (n := 40) (by norm_num))

/-- One later key. -/
def body : Code .standard 40 := ram[
  addr ← pk + one; addr ← addr + jx; cPa ← *addr; cPb ← ki; ⟪lexCode⟫;
  if cRes = one then [ flag ← zero ] else [ u ← u ];
  jx ← jx + one ]

/-- All later keys. -/
def loop : Code .standard 40 := .loop (.lt jx n) body

/-- **The test**: `1` iff `ks[i]` does not occur after `i`. -/
def program : Code .standard 40 := ram[
  one ← #1; zero ← #0; flag ← #1; n ← *pk; addr ← pk + one; addr ← addr + pi; ki ← *addr;
  jx ← pi + one; ⟪loop⟫ ]

/-- The instruction bound, for `n` keys of length at most `ℓ`. -/
def time (n ℓ : ℕ) : ℕ := n * (LexCmpW.time ℓ + 10 + 2) + 2 + 10

theorem time_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') : time n ℓ ≤ time n' ℓ' := by
  unfold time LexCmpW.time
  have : n * (22 * ℓ + 26 + 10 + 2) ≤ n' * (22 * ℓ' + 26 + 10 + 2) := Nat.mul_le_mul hn (by omega)
  omega

private theorem reg_ne {q : Fin 40} (hq : 16 ≤ q.val) (k : Fin 16) :
    natBank (k := 16) (n := 40) (by norm_num) k ≠ q :=
  natBank_ne _ hq k

/-- The invariant of the scan after the keys below `j`. -/
private def TInv (x₀ : Data 40) (ks : List (List ℕ)) (i : ℕ) (hi : i < ks.length) (j : ℕ)
    (y : Data 40) : Prop :=
  (∀ q : Fin 40, 16 ≤ q.val → q ≠ jx → q ≠ flag → q ≠ addr → q ≠ u → y.regs q = x₀.regs q) ∧
    y.mem = x₀.mem ∧ y.regs flag = if ks[i] ∈ (ks.take j).drop (i + 1) then 0 else 1

private theorem step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 40} {ks : List (List ℕ)} {i : ℕ}
    (hi : i < ks.length) {Pk Ki F ℓ : ℕ} (hpk : x₀.regs pk = Pk) (hki : x₀.regs ki = Ki)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hks : WordListListAt w x₀.mem Pk ks F) (hKi : WordListAt w x₀.mem Ki ks[i] F)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w F)
    (y : Data 40) (hy : TInv x₀ ks i hi (y.regs jx) y) (hge : i + 1 ≤ y.regs jx)
    (hlt : y.regs jx < ks.length) :
    ∃ z, ExecWithin w body y z (LexCmpW.time ℓ + 10) ∧ TInv x₀ ks i hi (y.regs jx + 1) z ∧
      z.regs jx = y.regs jx + 1 := by
  obtain ⟨hkeep, hmem, hfl⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs jx = j := ⟨_, rfl⟩
  rw [hj] at hfl hlt hge ⊢
  have ypk : y.regs pk = Pk := by
    rw [hkeep pk (by decide) (by decide) (by decide) (by decide) (by decide), hpk]
  have yki : y.regs ki = Ki := by
    rw [hkeep ki (by decide) (by decide) (by decide) (by decide) (by decide), hki]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by
    rw [hkeep zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have hKF := hks.1
  have hPj : WordListAt w y.mem (y.mem (Pk + 1 + j)) ks[j] F := by rw [hmem]; exact hks.2.2 j hlt
  obtain ⟨Q, hQ⟩ : ∃ Q, y.mem (Pk + 1 + j) = Q := ⟨_, rfl⟩
  rw [hQ] at hPj
  have f1 : Fits w (Pk + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pk + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  have htl : LexCmpW.time ks[j].length ≤ LexCmpW.time ℓ := by
    unfold LexCmpW.time
    have := hℓ _ (List.getElem_mem hlt)
    omega
  have hstep := drop_take_succ ks hge hlt
  unfold body
  wram_exec [ypk, yone, hj, hQ, yki]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cPa = Q := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Ki := by subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ addr → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ cPa := fun h => by subst h; simp at hq
    have n₂ : q ≠ cPb := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  wram_call (LexCmpW.exec_rename hw (natBank (k := 16) (n := 40) (by norm_num))
    (natBank_injective _) x₁ (l₁ := ks[j]) (l₂ := ks[i]) (f := F)
    (by show WordListAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁]; exact hPj)
    (by show WordListAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁, hmem]; exact hKi) hfit)
    with y₁ ⟨hres, hmem₁, -, -, hout₁⟩
  have hres' : y₁.regs cRes = SW19W.cmpCode ks[j] ks[i] := hres
  have k₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ addr → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (reg_ne hq), g₁ q hq h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), yone]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide), yzero]
  have y₁j : y₁.regs jx = j := by rw [k₁ jx (by decide) (by decide), hj]
  have y₁fl : y₁.regs flag = if ks[i] ∈ (ks.take j).drop (i + 1) then 0 else 1 := by
    rw [k₁ flag (by decide) (by decide), hfl]
  have hm₁ : y₁.mem = x₀.mem := by rw [hmem₁, em₁, hmem]
  obtain ⟨o, hov⟩ : ∃ o, y₁.regs cRes = o := ⟨_, rfl⟩
  rw [hres'] at hov
  by_cases h1 : ks[j] = ks[i]
  · have ho : o = 1 := by rw [← hov]; exact cmpCode_eq_one_iff.2 h1
    have hmemS : ks[i] ∈ (ks.take (j + 1)).drop (i + 1) := by
      rw [hstep, List.mem_append, List.mem_singleton]
      exact Or.inr h1.symm
    wram_exec [hov, ho, y₁one, y₁zero, y₁j]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp [hm₁], ?_⟩, by wram_simp [y₁j]⟩
    · wram_simp
      rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      rw [ite_eq_left hmemS]
  · have ho : o ≠ 1 := by rw [← hov]; exact fun h => h1 (cmpCode_eq_one_iff.1 h)
    have hmemS : ks[i] ∈ (ks.take (j + 1)).drop (i + 1) ↔ ks[i] ∈ (ks.take j).drop (i + 1) := by
      rw [hstep, List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.resolve_right fun e => h1 e.symm, Or.inl⟩
    wram_exec [hov, ho, y₁one, y₁j]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp [hm₁], ?_⟩, by wram_simp [y₁j]⟩
    · wram_simp
      rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      rw [y₁fl]
      by_cases hm : ks[i] ∈ (ks.take j).drop (i + 1)
      · rw [ite_eq_left hm, ite_eq_left (hmemS.2 hm)]
      · rw [ite_eq_right hm, ite_eq_right fun h => hm (hmemS.1 h)]

set_option maxHeartbeats 4000000 in
/-- **The test on the word RAM.** With keys `ks` at `pk` (`WordListListAt`, each of length at most
`ℓ`) below `f` and `i < |ks|` in `pi`, the flag is `0` if `ks[i]` occurs after `i` and `1`
otherwise; memory and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {ks : List (List ℕ)} {i f ℓ : ℕ}
    (hks : WordListListAt w x.mem (x.regs pk) ks f) (hpi : x.regs pi = i) (hi : i < ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time ks.length ℓ) ∧
      y.regs flag = (if ks[i] ∈ ks.drop (i + 1) then 0 else 1) ∧ y.mem = x.mem ∧
      y.regs pk = x.regs pk ∧ y.regs pi = x.regs pi := by
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs pk = v := ⟨_, rfl⟩
  rw [hPk] at hks
  have hKF := hks.1
  have hnv := hks.2.1
  obtain ⟨Ki, hKi⟩ : ∃ v, x.mem (Pk + 1 + i) = v := ⟨_, rfl⟩
  have hki : WordListAt w x.mem Ki ks[i] f := by rw [← hKi]; exact hks.2.2 i hi
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w (Pk + 1) := hfit.of_le (by omega)
  have f3 : Fits w (Pk + 1 + i) := hfit.of_le (by omega)
  have f4 : Fits w (i + 1) := hfit.of_le (by omega)
  have htm : (ks.length - (i + 1)) * (LexCmpW.time ℓ + 10 + 2) ≤
      ks.length * (LexCmpW.time ℓ + 10 + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have htm' : time ks.length ℓ = ks.length * (LexCmpW.time ℓ + 10 + 2) + 2 + 10 := rfl
  unfold program
  wram_exec [hPk, hnv, hpi, hKi]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀pk : y₀.regs pk = Pk := by subst hy₀; wram_simp [hPk]
  have y₀pi : y₀.regs pi = i := by subst hy₀; wram_simp [hpi]
  have y₀ki : y₀.regs ki = Ki := by subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀zero : y₀.regs zero = 0 := by subst hy₀; wram_simp
  have y₀n : y₀.regs n = ks.length := by subst hy₀; wram_simp
  have y₀j : y₀.regs jx = i + 1 := by subst hy₀; wram_simp
  have y₀fl : y₀.regs flag = 1 := by subst hy₀; wram_simp
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have hI₀ : TInv y₀ ks i hi (y₀.regs jx) y₀ := by
    rw [y₀j]
    refine ⟨fun _ _ _ _ _ _ => rfl, rfl, ?_⟩
    rw [y₀fl, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    simp
  obtain ⟨z, hz, ⟨-, hzk, hzm, hzfl⟩, -⟩ := ExecWithin.loop_count (index := jx) (limit := n)
    (N := ks.length) (T := LexCmpW.time ℓ + 10) (body := body)
    (fun j y => i + 1 ≤ j ∧ TInv y₀ ks i hi j y)
    (fun y hy => by
      rw [hy.2.1 n (by decide) (by decide) (by decide) (by decide) (by decide), y₀n])
    (fun y hy hlt => by
      obtain ⟨z, hz, hzI, hzj⟩ := step hw hi y₀pk y₀ki y₀one y₀zero (by rw [em₀]; exact hks)
        (by rw [em₀]; exact hki) hℓ hfit y hy.2 hy.1 hlt
      exact ⟨z, hz, ⟨by omega, hzI⟩, hzj⟩)
    (by rw [y₀j]; omega) ⟨by rw [y₀j], hI₀⟩
  rw [y₀j] at hz
  refine WP.of_execWithin hz ?_
  rw [List.take_of_length_le (le_refl _)] at hzfl
  refine ⟨by rw [htm']; omega, hzfl, by rw [hzm, em₀], ?_, ?_⟩
  · rw [hzk pk (by decide) (by decide) (by decide) (by decide) (by decide), y₀pk, hPk]
  · rw [hzk pi (by decide) (by decide) (by decide) (by decide) (by decide), y₀pi, hpi]

/-- `RepTestW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 40 → Fin r) (hg : g.Injective) (x : Data r)
    {ks : List (List ℕ)} {i f ℓ : ℕ} (hks : WordListListAt w x.mem (x.regs (g pk)) ks f)
    (hpi : x.regs (g pi) = i) (hi : i < ks.length) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time ks.length ℓ) ∧
      y.regs (g flag) = (if ks[i] ∈ ks.drop (i + 1) then 0 else 1) ∧ y.mem = x.mem ∧
      y.regs (g pk) = x.regs (g pk) ∧ y.regs (g pi) = x.regs (g pi) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hks hpi hi hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end RepTestW

/-! ### `RepW`: the deduplicated keys -/

namespace RepW

/-- The bank of `RepTestW`. -/
abbrev tb : Fin 40 → Fin 64 := natBank (k := 40) (n := 64) (by norm_num)

/-- Bank register: `RepTestW.pk`. -/
abbrev tPk : Fin 64 := tb RepTestW.pk
/-- Bank register: `RepTestW.pi`. -/
abbrev tPi : Fin 64 := tb RepTestW.pi
/-- Bank register: `RepTestW.flag`. -/
abbrev tFlag : Fin 64 := tb RepTestW.flag
/-- Input: the keys (kept). -/
abbrev pk : Fin 64 := 40
/-- The frontier. -/
abbrev frontier : Fin 64 := 41
/-- Output: the array of the deduplicated keys. -/
abbrev res : Fin 64 := 42
/-- The number of keys. -/
abbrev n : Fin 64 := 43
/-- The index. -/
abbrev ii : Fin 64 := 44
/-- The number of kept keys. -/
abbrev cnt : Fin 64 := 45
/-- The write cursor. -/
abbrev pos : Fin 64 := 46
/-- Address scratch. -/
abbrev addr : Fin 64 := 47
/-- Constant one. -/
abbrev one : Fin 64 := 48
/-- Value scratch. -/
abbrev u : Fin 64 := 49

/-- `RepTestW` in its bank. -/
def testCode : Code .standard 64 := RepTestW.program.rename tb

/-- One key of the counting pass. -/
def countBody : Code .standard 64 := ram[
  tPk ← pk; tPi ← ii; ⟪testCode⟫; if tFlag = one then [ cnt ← cnt + one ] else [ u ← u ];
  ii ← ii + one ]

/-- The counting pass. -/
def countLoop : Code .standard 64 := .loop (.lt ii n) countBody

/-- One key of the writing pass. -/
def writeBody : Code .standard 64 := ram[
  tPk ← pk; tPi ← ii; ⟪testCode⟫;
  if tFlag = one then [ addr ← pk + one; addr ← addr + ii; u ← *addr; *pos ← u; pos ← pos + one ]
  else [ u ← u ];
  ii ← ii + one ]

/-- The writing pass. -/
def writeLoop : Code .standard 64 := .loop (.lt ii n) writeBody

/-- **The deduplicated keys**: their number at the frontier, then pointers to them. -/
def program : Code .standard 64 := ram[
  one ← #1; n ← *pk; cnt ← #0; ii ← #0; ⟪countLoop⟫;
  res ← frontier; *res ← cnt; pos ← res + one; ii ← #0; ⟪writeLoop⟫; frontier ← pos ]

/-- The instruction bound, for `n` keys of length at most `ℓ`. -/
def time (n ℓ : ℕ) : ℕ :=
  n * (RepTestW.time n ℓ + 6 + 2) + 2 + n * (RepTestW.time n ℓ + 12 + 2) + 2 + 10

/-- The cells used, for `n` keys. -/
def alloc (n : ℕ) : ℕ := n + 1

theorem time_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') : time n ℓ ≤ time n' ℓ' := by
  unfold time
  have h := RepTestW.time_mono hn hℓ
  have h₁ : n * (RepTestW.time n ℓ + 6 + 2) ≤ n' * (RepTestW.time n' ℓ' + 6 + 2) :=
    Nat.mul_le_mul hn (by omega)
  have h₂ : n * (RepTestW.time n ℓ + 12 + 2) ≤ n' * (RepTestW.time n' ℓ' + 12 + 2) :=
    Nat.mul_le_mul hn (by omega)
  omega

private theorem reg_ne {q : Fin 64} (hq : 40 ≤ q.val) (k : Fin 40) : tb k ≠ q :=
  natBank_ne _ hq k

/-- The invariant of the counting pass after `i` keys. -/
private def CInv (x₀ : Data 64) (ks : List (List ℕ)) (i : ℕ) (y : Data 64) : Prop :=
  (∀ q : Fin 64, 40 ≤ q.val → q ≠ ii → q ≠ cnt → q ≠ u → y.regs q = x₀.regs q) ∧
    y.mem = x₀.mem ∧ y.regs cnt + (ks.drop i).dedup.length = ks.dedup.length

private theorem count_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 64} {ks : List (List ℕ)} {Pk F ℓ : ℕ}
    (hpk : x₀.regs pk = Pk) (hone : x₀.regs one = 1) (hks : WordListListAt w x₀.mem Pk ks F)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w F)
    (y : Data 64) (hy : CInv x₀ ks (y.regs ii) y) (hlt : y.regs ii < ks.length) :
    ∃ z, ExecWithin w countBody y z (RepTestW.time ks.length ℓ + 6) ∧
      CInv x₀ ks (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hkeep, hmem, hc⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hc hlt ⊢
  have ypk : y.regs pk = Pk := by
    rw [hkeep pk (by decide) (by decide) (by decide) (by decide), hpk]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide), hone]
  have hKF := hks.1
  have hdl : (ks.drop i).dedup.length ≤ ks.dedup.length := by omega
  have hdl' : ks.dedup.length ≤ ks.length := (List.dedup_sublist ks).length_le
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold countBody
  wram_exec [ypk, hi]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁pk : x₁.regs tPk = Pk := by subst hx₁; wram_simp
  have x₁pi : x₁.regs tPi = i := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 64, 40 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ tPk := (reg_ne hq _).symm
    have n₂ : q ≠ tPi := (reg_ne hq _).symm
    subst hx₁; wram_simp
  wram_call (RepTestW.exec_rename hw tb (natBank_injective _) x₁ (ks := ks) (i := i) (f := F)
    (ℓ := ℓ) (by rw [x₁pk, em₁, hmem]; exact hks) x₁pi hlt hℓ hfit)
    with y₁ ⟨hfl, hmem₁, -, -, hout₁⟩
  have hfl' : y₁.regs tFlag = if ks[i] ∈ ks.drop (i + 1) then 0 else 1 := hfl
  have k₁ : ∀ q : Fin 64, 40 ≤ q.val → y₁.regs q = y.regs q :=
    fun q hq => by rw [hout₁ q (reg_ne hq), g₁ q hq]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), yone]
  have y₁i : y₁.regs ii = i := by rw [k₁ ii (by decide), hi]
  have y₁c : y₁.regs cnt + (ks.drop i).dedup.length = ks.dedup.length := by
    rw [k₁ cnt (by decide)]; exact hc
  have hm₁ : y₁.mem = x₀.mem := by rw [hmem₁, em₁, hmem]
  have hdd := dedup_drop_eq ks hlt
  by_cases hm : ks[i] ∈ ks.drop (i + 1)
  · rw [ite_eq_left hm] at hfl' hdd
    have h0 : y₁.regs tFlag ≠ 1 := by rw [hfl']; omega
    wram_exec [h0, y₁i, y₁one]
    refine ⟨⟨fun q hq h₁ h₂ h₃ => ?_, by wram_simp [hm₁], ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq, hkeep q hq h₁ h₂ h₃]
    · wram_simp
      rw [← hdd]
      exact y₁c
  · rw [ite_eq_right hm] at hfl' hdd
    have hdl₂ := congrArg List.length hdd
    rw [List.length_cons] at hdl₂
    have f4 : Fits w (y₁.regs cnt + 1) := hfit.of_le (by omega)
    wram_exec [hfl', y₁one, y₁i]
    refine ⟨⟨fun q hq h₁ h₂ h₃ => ?_, by wram_simp [hm₁], ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq, hkeep q hq h₁ h₂ h₃]
    · wram_simp
      omega

/-- The invariant of the writing pass after `i` keys (`m₁`: the memory at its start). -/
private def WInv (w : ℕ) (x₀ : Data 64) (ks : List (List ℕ)) (F : ℕ) (m₁ : ℕ → ℕ) (i : ℕ)
    (y : Data 64) : Prop :=
  (∀ q : Fin 64, 40 ≤ q.val → q ≠ ii → q ≠ pos → q ≠ addr → q ≠ u → y.regs q = x₀.regs q) ∧
    ∃ E : List (List ℕ), E ++ (ks.drop i).dedup = ks.dedup ∧ y.regs pos = F + 1 + E.length ∧
      (∀ t (ht : t < E.length), WordListAt w m₁ (y.mem (F + 1 + t)) E[t] F) ∧
      ∀ a, (a < F + 1 ∨ F + 1 + E.length ≤ a) → y.mem a = m₁ a

set_option maxHeartbeats 4000000 in
private theorem write_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 64} {ks : List (List ℕ)}
    {Pk F ℓ : ℕ} (hpk : x₀.regs pk = Pk) (hone : x₀.regs one = 1)
    (hks : WordListListAt w x₀.mem Pk ks F) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w (F + 1 + ks.length))
    (y : Data 64) (hy : WInv w x₀ ks F x₀.mem (y.regs ii) y) (hlt : y.regs ii < ks.length) :
    ∃ z, ExecWithin w writeBody y z (RepTestW.time ks.length ℓ + 12) ∧
      WInv w x₀ ks F x₀.mem (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hkeep, E, hE, hpos, hwr, hfr⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hE hlt ⊢
  have ypk : y.regs pk = Pk := by
    rw [hkeep pk (by decide) (by decide) (by decide) (by decide) (by decide), hpk]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hKF := hks.1
  have ylow : ∀ a < F, y.mem a = x₀.mem a := fun a ha => hfr a (Or.inl (by omega))
  have hEl : E.length + (ks.drop i).dedup.length = ks.dedup.length := by
    rw [← hE, List.length_append]
  have hdl' : ks.dedup.length ≤ ks.length := (List.dedup_sublist ks).length_le
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  have f1 : Fits w (Pk + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pk + 1 + i) := hfit.of_le (by omega)
  unfold writeBody
  wram_exec [ypk, hi]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁pk : x₁.regs tPk = Pk := by subst hx₁; wram_simp
  have x₁pi : x₁.regs tPi = i := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 64, 40 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ tPk := (reg_ne hq _).symm
    have n₂ : q ≠ tPi := (reg_ne hq _).symm
    subst hx₁; wram_simp
  wram_call (RepTestW.exec_rename hw tb (natBank_injective _) x₁ (ks := ks) (i := i) (f := F)
    (ℓ := ℓ) (by rw [x₁pk, em₁]; exact hks.mono_mem ylow) x₁pi hlt hℓ (hfit.of_le (by omega)))
    with y₁ ⟨hfl, hmem₁, -, -, hout₁⟩
  have hfl' : y₁.regs tFlag = if ks[i] ∈ ks.drop (i + 1) then 0 else 1 := hfl
  have k₁ : ∀ q : Fin 64, 40 ≤ q.val → y₁.regs q = y.regs q :=
    fun q hq => by rw [hout₁ q (reg_ne hq), g₁ q hq]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), yone]
  have y₁i : y₁.regs ii = i := by rw [k₁ ii (by decide), hi]
  have y₁pk : y₁.regs pk = Pk := by rw [k₁ pk (by decide), ypk]
  have y₁pos : y₁.regs pos = F + 1 + E.length := by rw [k₁ pos (by decide), hpos]
  have hm₁ : y₁.mem = y.mem := by rw [hmem₁, em₁]
  have hdd := dedup_drop_eq ks hlt
  by_cases hm : ks[i] ∈ ks.drop (i + 1)
  · rw [ite_eq_left hm] at hfl' hdd
    have h0 : y₁.regs tFlag ≠ 1 := by rw [hfl']; omega
    wram_exec [h0, y₁i, y₁one]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, E, by rw [← hdd]; exact hE, ?_, fun t ht => ?_,
      fun a ha => ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq, hkeep q hq h₁ h₂ h₃ h₄]
    · wram_simp
      exact y₁pos
    · wram_simp
      rw [hm₁]
      exact hwr t ht
    · wram_simp
      rw [hm₁]
      exact hfr a ha
  · rw [ite_eq_right hm] at hfl' hdd
    have hdl₂ := congrArg List.length hdd
    rw [List.length_cons] at hdl₂
    have hrd : y₁.mem (Pk + 1 + i) = x₀.mem (Pk + 1 + i) := by rw [hm₁, ylow _ (by omega)]
    have f4 : Fits w (F + 1 + E.length + 1) := hfit.of_le (by omega)
    wram_exec [hfl', y₁one, y₁i, y₁pk, y₁pos, hrd]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, E ++ [ks[i]], ?_, ?_, fun t ht => ?_,
      fun a ha => ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq, hkeep q hq h₁ h₂ h₃ h₄]
    · rw [List.append_assoc, List.singleton_append, ← hdd]
      exact hE
    · wram_simp
      rw [List.length_append, List.length_singleton]
      omega
    · rw [List.length_append, List.length_singleton] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [List.getElem_append_left ht]
        wram_simp
        rw [hm₁]
        exact hwr t ht
      · rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        wram_simp
        exact hks.2.2 i hlt
    · rw [List.length_append, List.length_singleton] at ha
      wram_simp
      rw [hm₁]
      exact hfr a (by omega)

set_option maxHeartbeats 8000000 in
/-- **The deduplicated keys on the word RAM.** With keys `ks` at `pk` (`WordListListAt`, each of
length at most `ℓ`) below the frontier `f`, the program writes the array of `ks.dedup` (pointers to
the given keys) at `f` (left in `res`), ending exactly at `f + 1 + |ks.dedup|`, within
`time |ks| ℓ` instructions. Memory below `f` and `pk` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 64) {ks : List (List ℕ)} {f ℓ : ℕ}
    (hf : x.regs frontier = f) (hks : WordListListAt w x.mem (x.regs pk) ks f)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (f + alloc ks.length)) :
    ∃ y, ExecWithin w program x y (time ks.length ℓ) ∧ y.regs res = f ∧
      WordListListAt w y.mem f ks.dedup (y.regs frontier) ∧
      y.regs frontier = f + 1 + ks.dedup.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pk = x.regs pk := by
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs pk = v := ⟨_, rfl⟩
  rw [hPk] at hks
  have hKF := hks.1
  have hnv := hks.2.1
  have hdl' : ks.dedup.length ≤ ks.length := (List.dedup_sublist ks).length_le
  have hal : alloc ks.length = ks.length + 1 := rfl
  have f1 : Fits w 1 := fits_one (by omega)
  have hfitf : Fits w f := hfit.of_le (by omega)
  have htm : time ks.length ℓ = ks.length * (RepTestW.time ks.length ℓ + 6 + 2) + 2 +
      ks.length * (RepTestW.time ks.length ℓ + 12 + 2) + 2 + 10 := rfl
  unfold program
  wram_exec [hPk, hnv]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀pk : y₀.regs pk = Pk := by subst hy₀; wram_simp [hPk]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀n : y₀.regs n = ks.length := by subst hy₀; wram_simp
  have y₀c : y₀.regs cnt = 0 := by subst hy₀; wram_simp
  have y₀i : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have y₀f : y₀.regs frontier = f := by subst hy₀; wram_simp [hf]
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have hI₀ : CInv y₀ ks (y₀.regs ii) y₀ := by
    rw [y₀i]
    exact ⟨fun _ _ _ _ _ => rfl, rfl, by rw [y₀c, List.drop_zero]; simp⟩
  obtain ⟨z, hz, ⟨hzk, hzm, hzc⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := n)
    (N := ks.length) (T := RepTestW.time ks.length ℓ + 6) (body := countBody) (CInv y₀ ks)
    (fun y hy => by rw [hy.1 n (by decide) (by decide) (by decide) (by decide), y₀n])
    (fun y hy hlt => count_step hw y₀pk y₀one (by rw [em₀]; exact hks) hℓ hfitf y hy hlt)
    (by omega) hI₀
  rw [y₀i, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  rw [List.drop_of_length_le (le_refl _), List.dedup_nil, List.length_nil, Nat.add_zero] at hzc
  have zf : z.regs frontier = f := by
    rw [hzk frontier (by decide) (by decide) (by decide) (by decide), y₀f]
  have zone : z.regs one = 1 := by
    rw [hzk one (by decide) (by decide) (by decide) (by decide), y₀one]
  have hzm' : z.mem = x.mem := by rw [hzm, em₀]
  have ff : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [zf, hzc, zone]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁pk : y₁.regs pk = Pk := by
    subst hy₁; wram_simp
    rw [hzk pk (by decide) (by decide) (by decide) (by decide), y₀pk]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [zone]
  have y₁n : y₁.regs n = ks.length := by
    subst hy₁; wram_simp
    rw [hzk n (by decide) (by decide) (by decide) (by decide), y₀n]
  have y₁i : y₁.regs ii = 0 := by subst hy₁; wram_simp
  have y₁pos : y₁.regs pos = f + 1 := by subst hy₁; wram_simp [zf]
  have y₁res : y₁.regs res = f := by subst hy₁; wram_simp [zf]
  have em₁ : y₁.mem = Function.update x.mem f ks.dedup.length := by
    subst hy₁; wram_simp [zf, hzc, hzm']
  have y₁low : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega)]
  have hI₁ : WInv w y₁ ks f y₁.mem (y₁.regs ii) y₁ := by
    rw [y₁i]
    exact ⟨fun _ _ _ _ _ _ => rfl, [], by rw [List.nil_append, List.drop_zero],
      by rw [y₁pos]; simp, fun t ht => absurd ht (by simp), fun _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨hz₂k, E, hE, hz₂pos, hz₂wr, hz₂fr⟩, -⟩ := ExecWithin.loop_count (index := ii)
    (limit := n) (N := ks.length) (T := RepTestW.time ks.length ℓ + 12) (body := writeBody)
    (WInv w y₁ ks f y₁.mem)
    (fun y hy => by
      rw [hy.1 n (by decide) (by decide) (by decide) (by decide) (by decide), y₁n])
    (fun y hy hlt => write_step hw y₁pk y₁one ((hks.mono_mem y₁low).mono (by omega)) hℓ
      (hfit.of_le (by omega)) y hy hlt)
    (by omega) hI₁
  rw [y₁i, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  rw [List.drop_of_length_le (le_refl _), List.dedup_nil, List.append_nil] at hE
  subst hE
  have hlow₂ : ∀ a < f, z₂.mem a = y₁.mem a := fun a ha => hz₂fr a (Or.inl (by omega))
  wram_exec [hz₂pos]
  refine ⟨?_, ⟨by wram_simp; omega, ?_, fun t ht => ?_⟩, by wram_simp, fun a ha => ?_, ?_⟩
  · wram_simp
    rw [hz₂k res (by decide) (by decide) (by decide) (by decide) (by decide), y₁res]
  · wram_simp
    rw [hz₂fr f (Or.inl (by omega)), em₁, Function.update_self]
  · wram_simp
    exact ((hz₂wr t ht).mono_mem hlow₂).mono (by omega)
  · wram_simp
    rw [hlow₂ a ha, y₁low a ha]
  · wram_simp
    rw [hz₂k pk (by decide) (by decide) (by decide) (by decide) (by decide), y₁pk, hPk]

/-- `RepW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 64 → Fin r) (hg : g.Injective) (x : Data r)
    {ks : List (List ℕ)} {f ℓ : ℕ} (hf : x.regs (g frontier) = f)
    (hks : WordListListAt w x.mem (x.regs (g pk)) ks f) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w (f + alloc ks.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time ks.length ℓ) ∧ y.regs (g res) = f ∧
      WordListListAt w y.mem f ks.dedup (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + ks.dedup.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pk) = x.regs (g pk) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hks hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end RepW

/-! ### `BundlesW`: the bundles -/

namespace BundlesW

/-- The shared bank of `RepW` and `ClassBlocksW`. -/
abbrev rb : Fin 64 → Fin 80 := natBank (k := 64) (n := 80) (by norm_num)

/-- Bank register: `RepW.pk`. -/
abbrev rPk : Fin 80 := rb RepW.pk
/-- Bank register: `RepW.frontier`. -/
abbrev rFr : Fin 80 := rb RepW.frontier
/-- Bank register: `RepW.res`. -/
abbrev rRes : Fin 80 := rb RepW.res
/-- Bank register: `ClassBlocksW.pe`. -/
abbrev cPe : Fin 80 := rb ClassBlocksW.pe
/-- Bank register: `ClassBlocksW.pk`. -/
abbrev cPk : Fin 80 := rb ClassBlocksW.pk
/-- Bank register: `ClassBlocksW.pK`. -/
abbrev cPK : Fin 80 := rb ClassBlocksW.pK
/-- Bank register: `ClassBlocksW.frontier`. -/
abbrev cFr : Fin 80 := rb ClassBlocksW.frontier
/-- Bank register: `ClassBlocksW.res`. -/
abbrev cRes : Fin 80 := rb ClassBlocksW.res
/-- Input: the entries (kept). -/
abbrev pe : Fin 80 := 64
/-- Input: the keys (kept). -/
abbrev pk : Fin 80 := 65
/-- The frontier. -/
abbrev frontier : Fin 80 := 66
/-- Output: the bundles. -/
abbrev res : Fin 80 := 67
/-- The deduplicated keys. -/
abbrev rk : Fin 80 := 68

/-- `RepW` in the bank. -/
def repCode : Code .standard 80 := RepW.program.rename rb
/-- `ClassBlocksW` in the bank. -/
def classCode : Code .standard 80 := ClassBlocksW.program.rename rb

/-- **The bundles**: the deduplicated keys, then their classes. -/
def program : Code .standard 80 := ram[
  rPk ← pk; rFr ← frontier; ⟪repCode⟫; rk ← rRes; frontier ← rFr;
  cPe ← pe; cPk ← pk; cPK ← rk; cFr ← frontier; ⟪classCode⟫; res ← cRes; frontier ← cFr ]

/-- The instruction bound, for `n` entries and keys of length at most `ℓ`. -/
def time (n ℓ : ℕ) : ℕ := RepW.time n ℓ + ClassBlocksW.time n n ℓ + 12

/-- The cells used, for `n` entries. -/
def alloc (n : ℕ) : ℕ := RepW.alloc n + ClassBlocksW.alloc n n

theorem time_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') : time n ℓ ≤ time n' ℓ' := by
  unfold time
  have := RepW.time_mono hn hℓ
  have := ClassBlocksW.time_mono hn hn hℓ
  omega

theorem alloc_mono {n n' : ℕ} (hn : n ≤ n') : alloc n ≤ alloc n' := by
  unfold alloc RepW.alloc
  have := ClassBlocksW.alloc_mono hn hn
  omega

private theorem breg_ne {q : Fin 80} (hq : 64 ≤ q.val) (k : Fin 64) : rb k ≠ q :=
  natBank_ne _ hq k

set_option maxHeartbeats 4000000 in
/-- **The bundles on the word RAM.** With the entries `es` at `pe` (`PairListAt`) and their keys
`ks` at `pk` (`WordListListAt`, `|ks| = |es|`, each of length at most `ℓ`), all below the frontier
`f`, the program writes the bundles `(bundles Prod.snd (es.zip ks)).map (List.map Prod.fst)`
(`PairListListAt`) at the address left in `res`, within `time |ks| ℓ` instructions and
`alloc |ks|` cells. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {es : List (ℕ × ℕ)} {ks : List (List ℕ)}
    {f ℓ : ℕ} (hf : x.regs frontier = f) (he : PairListAt w x.mem (x.regs pe) es f)
    (hks : WordListListAt w x.mem (x.regs pk) ks f) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (f + alloc ks.length)) :
    ∃ y, ExecWithin w program x y (time ks.length ℓ) ∧ f ≤ y.regs res ∧
      PairListListAt w y.mem (y.regs res) ((bundles Prod.snd (es.zip ks)).map (List.map Prod.fst))
        (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc ks.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pe = x.regs pe ∧ y.regs pk = x.regs pk := by
  obtain ⟨Pe, hPe⟩ : ∃ v, x.regs pe = v := ⟨_, rfl⟩
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs pk = v := ⟨_, rfl⟩
  rw [hPe] at he
  rw [hPk] at hks
  have hal : alloc ks.length = RepW.alloc ks.length + ClassBlocksW.alloc ks.length ks.length :=
    rfl
  have hdl : ks.dedup.length ≤ ks.length := (List.dedup_sublist ks).length_le
  have hca := ClassBlocksW.alloc_mono hdl (le_refl ks.length)
  have hct := ClassBlocksW.time_mono hdl (le_refl ks.length) (le_refl ℓ)
  have htm : time ks.length ℓ = RepW.time ks.length ℓ +
      ClassBlocksW.time ks.length ks.length ℓ + 12 := rfl
  have hRa : RepW.alloc ks.length = ks.length + 1 := rfl
  unfold program
  wram_exec [hPk, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁pk : x₁.regs rPk = Pk := by subst hx₁; wram_simp [hPk]
  have x₁fr : x₁.regs rFr = f := by subst hx₁; wram_simp [hf]
  have g₁ : ∀ q : Fin 80, 64 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ rPk := (breg_ne hq _).symm
    have n₂ : q ≠ rFr := (breg_ne hq _).symm
    subst hx₁; wram_simp
  wram_call (RepW.exec_rename hw rb (natBank_injective _) x₁ (ks := ks) (f := f) (ℓ := ℓ)
    x₁fr (by rw [x₁pk, em₁]; exact hks) hℓ (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hdd₁, hfr₁, hmem₁, -, hout₁⟩
  have k₁ : ∀ q : Fin 80, 64 ≤ q.val → y₁.regs q = x.regs q :=
    fun q hq => by rw [hout₁ q (breg_ne hq), g₁ q hq]
  have hres₁' : y₁.regs rRes = f := hres₁
  have hfr₁' : y₁.regs rFr = f + 1 + ks.dedup.length := hfr₁
  have hdd₁' : WordListListAt w y₁.mem f ks.dedup (y₁.regs rFr) := hdd₁
  rw [hfr₁'] at hdd₁'
  have y₁low : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pe : y₁.regs pe = Pe := by rw [k₁ pe (by decide), hPe]
  have y₁pk : y₁.regs pk = Pk := by rw [k₁ pk (by decide), hPk]
  wram_exec [hres₁', hfr₁', y₁pe, y₁pk]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂pe : x₂.regs cPe = Pe := by subst hx₂; wram_simp
  have x₂pk : x₂.regs cPk = Pk := by subst hx₂; wram_simp
  have x₂pK : x₂.regs cPK = f := by subst hx₂; wram_simp
  have x₂fr : x₂.regs cFr = f + 1 + ks.dedup.length := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 80, 64 ≤ q.val → q ≠ rk → q ≠ frontier → x₂.regs q = x.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ cPe := (breg_ne hq _).symm
    have n₂ : q ≠ cPk := (breg_ne hq _).symm
    have n₃ : q ≠ cPK := (breg_ne hq _).symm
    have n₄ : q ≠ cFr := (breg_ne hq _).symm
    subst hx₂; wram_simp
    exact k₁ q hq
  wram_call (ClassBlocksW.exec_rename hw rb (natBank_injective _) x₂ (es := es) (ks := ks)
    (K := ks.dedup) (f := f + 1 + ks.dedup.length) (ℓ := ℓ) x₂fr
    (by rw [x₂pe, em₂]; exact (he.mono_mem y₁low).mono (by omega))
    (by rw [x₂pk, em₂]; exact (hks.mono_mem y₁low).mono (by omega))
    (by rw [x₂pK, em₂]; exact hdd₁') hlen hℓ (hfit.of_le (by omega)))
    with y₂ ⟨hlo₂, hcl₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 80, 64 ≤ q.val → q ≠ rk → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by rw [hout₂ q (breg_ne hq), g₂ q hq h₁ h₂]
  have hlo₂' : f + 1 + ks.dedup.length ≤ y₂.regs cRes := hlo₂
  have hcl₂' : PairListListAt w y₂.mem (y₂.regs cRes) (ks.dedup.map (classOf es ks))
      (y₂.regs cFr) := hcl₂
  have hhi₂' : y₂.regs cFr ≤ f + 1 + ks.dedup.length +
      ClassBlocksW.alloc ks.dedup.length ks.length := hhi₂
  rw [← bundles_zip_eq hlen] at hcl₂'
  wram_exec
  refine ⟨by wram_simp; omega, by wram_simp; exact hcl₂', by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₂ a (by omega), em₂, y₁low a ha], ?_, ?_⟩
  · wram_simp
    rw [k₂ pe (by decide) (by decide) (by decide)]
  · wram_simp
    rw [k₂ pk (by decide) (by decide) (by decide)]

/-- `BundlesW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 80 → Fin r) (hg : g.Injective) (x : Data r)
    {es : List (ℕ × ℕ)} {ks : List (List ℕ)} {f ℓ : ℕ} (hf : x.regs (g frontier) = f)
    (he : PairListAt w x.mem (x.regs (g pe)) es f)
    (hks : WordListListAt w x.mem (x.regs (g pk)) ks f) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (f + alloc ks.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time ks.length ℓ) ∧ f ≤ y.regs (g res) ∧
      PairListListAt w y.mem (y.regs (g res))
        ((bundles Prod.snd (es.zip ks)).map (List.map Prod.fst)) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc ks.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g pk) = x.regs (g pk) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf he hks hlen hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end BundlesW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
