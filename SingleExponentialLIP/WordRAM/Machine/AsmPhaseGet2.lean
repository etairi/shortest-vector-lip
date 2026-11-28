import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet

/-!
# Lemma 18 on the word RAM: the pending maps of the labels

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

* Level F: `asmKeys_eq_foldl` (the pending maps are applied head first, a left fold),
  `keysUpTo ks z i` (the value after the first `i` maps), the step times `keyTime` and their sum
  `keysSum` along the run (`keyTime_le_keysSum`).
* **`AsmKeysW`** (`AsmKeysW.exec`): `asmKeys ks z` from the pending maps `ks`
  (`Step4CoW.AsmKeysAt`) and a label `z` (`VecAt`): for each map, the translation `a + cur`
  (`VecAddW`) or the label map `actF basis g cur` (`ActListW` on a singleton).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n : ℕ}

/-! ### Level F -/

section LevelF

/-- **The pending maps are a left fold.** -/
theorem asmKeys_eq_foldl : ∀ (ks : List (AsmKey n)) (z : Vec n),
    asmKeys ks z = ks.foldl (fun z k => k.eval z) z
  | [], _ => rfl
  | k :: ks, z => by rw [asmKeys, List.foldl_cons, asmKeys_eq_foldl ks]

/-- The label after the first `i` pending maps. -/
def keysUpTo (ks : List (AsmKey n)) (z : Vec n) (i : ℕ) : Vec n :=
  (ks.take i).foldl (fun z k => k.eval z) z

/-- No pending map applied. -/
theorem keysUpTo_zero (ks : List (AsmKey n)) (z : Vec n) : keysUpTo ks z 0 = z := by
  simp [keysUpTo]

/-- One more pending map. -/
theorem keysUpTo_succ {ks : List (AsmKey n)} {z : Vec n} {i : ℕ} (hi : i < ks.length) :
    keysUpTo ks z (i + 1) = ks[i].eval (keysUpTo ks z i) := by
  unfold keysUpTo
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- All pending maps applied. -/
theorem keysUpTo_length (ks : List (AsmKey n)) (z : Vec n) :
    keysUpTo ks z ks.length = asmKeys ks z := by
  rw [keysUpTo, List.take_length, asmKeys_eq_foldl]

/-- The instruction bound of one pending map at the label `cur`. -/
def keyTime : AsmKey n → Vec n → ℕ
  | .shift a, cur => VecAddW.time a cur
  | .act _ basis g, cur => ActListW.time basis g [cur]

/-- The instruction bounds of the pending maps along the run from `z`. -/
def keysSum : List (AsmKey n) → Vec n → ℕ
  | [], _ => 0
  | k :: ks, z => keyTime k z + keysSum ks (k.eval z)

/-- Each step of the run costs at most the sum. -/
theorem keyTime_le_keysSum : ∀ (ks : List (AsmKey n)) (z : Vec n) (i : ℕ) (hi : i < ks.length),
    keyTime ks[i] (keysUpTo ks z i) ≤ keysSum ks z
  | [], _, _, hi => absurd hi (by simp)
  | k :: ks, z, 0, _ => by
    rw [keysUpTo_zero]
    exact Nat.le_add_right _ _
  | k :: ks, z, i + 1, hi => by
    have h₁ : keysUpTo (k :: ks) z (i + 1) = keysUpTo ks (k.eval z) i := by
      simp only [keysUpTo, List.take_succ_cons, List.foldl_cons]
    rw [h₁, List.getElem_cons_succ]
    exact (keyTime_le_keysSum ks (k.eval z) i (by simpa using hi)).trans (Nat.le_add_left _ _)

end LevelF

/-! ### The pending maps on the word RAM -/

namespace AsmKeysW

/-- Input: the pending maps (preserved). -/
abbrev pk : Fin 190 := 160
/-- Input: the label (preserved). -/
abbrev pz : Fin 190 := 161
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 190 := 162
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 190 := 163
/-- The first free address. -/
abbrev frontier : Fin 190 := 164
/-- Output: the mapped label. -/
abbrev res : Fin 190 := 165
/-- Constant one. -/
abbrev one : Fin 190 := 166
/-- Constant two. -/
abbrev two : Fin 190 := 167
/-- Constant three. -/
abbrev three : Fin 190 := 168
/-- Constant zero. -/
abbrev zero : Fin 190 := 169
/-- The number of pending maps. -/
abbrev len : Fin 190 := 170
/-- The loop index. -/
abbrev ii : Fin 190 := 171
/-- The current label. -/
abbrev cur : Fin 190 := 172
/-- The current pending map. -/
abbrev kp : Fin 190 := 173
/-- Its tag. -/
abbrev tag : Fin 190 := 174
/-- Scratch. -/
abbrev t : Fin 190 := 175
/-- Scratch. -/
abbrev s : Fin 190 := 176
/-- The dimension of the labels. -/
abbrev nn : Fin 190 := 177

/-- Bank register `VecAddW.pa`. -/
abbrev vPa : Fin 190 := 106
/-- Bank register `VecAddW.pz`. -/
abbrev vPz : Fin 190 := 107
/-- Bank register `VecAddW.beta`. -/
abbrev vBeta : Fin 190 := 108
/-- Bank register `VecAddW.half`. -/
abbrev vHalf : Fin 190 := 109
/-- Bank register `VecAddW.frontier`. -/
abbrev vFrontier : Fin 190 := 110
/-- Bank register `VecAddW.res`. -/
abbrev vRes : Fin 190 := 111
/-- Bank register `ActListW.pb`. -/
abbrev aPb : Fin 190 := 142
/-- Bank register `ActListW.pg`. -/
abbrev aPg : Fin 190 := 143
/-- Bank register `ActListW.pl`. -/
abbrev aPl : Fin 190 := 144
/-- Bank register `ActListW.beta`. -/
abbrev aBeta : Fin 190 := 145
/-- Bank register `ActListW.half`. -/
abbrev aHalf : Fin 190 := 146
/-- Bank register `ActListW.frontier`. -/
abbrev aFrontier : Fin 190 := 147
/-- Bank register `ActListW.res`. -/
abbrev aRes : Fin 190 := 148

/-- The bank of `VecAddW`. -/
abbrev bV : Fin 124 → Fin 190 := natBank (by norm_num)
/-- The bank of `ActListW`. -/
abbrev bA : Fin 160 → Fin 190 := natBank (by norm_num)

/-- **One pending map**: a translation (`VecAddW`) or a label map (`ActListW` on the singleton
`[1, n, →cur]`). -/
def body : Code .standard 190 := ram[
  t ← pk + one; t ← t + ii; kp ← *t; tag ← *kp;
  if tag = zero then [
    t ← kp + one; t ← *t;
    vPa ← t; vPz ← cur; vBeta ← beta; vHalf ← half; vFrontier ← frontier;
    ⟪VecAddW.program.rename bV⟫;
    cur ← vRes; frontier ← vFrontier ]
  else [
    s ← frontier; *s ← one; t ← s + one; nn ← *cur; *t ← nn; t ← s + two; *t ← cur;
    frontier ← s + three;
    t ← kp + two; t ← *t; aPb ← t; t ← kp + three; t ← *t; aPg ← t; aPl ← s;
    aBeta ← beta; aHalf ← half; aFrontier ← frontier;
    ⟪ActListW.program.rename bA⟫;
    t ← aRes; t ← t + two; cur ← *t; frontier ← aFrontier ];
  ii ← ii + one ]

/-- **The pending maps**: the body for every map, from the label `z`. -/
def program : Code .standard 190 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; len ← *pk; cur ← pz; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  res ← cur ]

/-- **The instruction bound** (also a bound on the cells). -/
def time (ks : List (AsmKey n)) (z : Vec n) : ℕ := ks.length * (keysSum ks z + 62) + 20

/-- **The invariant of the loop** after `i` pending maps, for the per-map allowance `S`. -/
def Inv (w : ℕ) (x : Data 190) (ks : List (AsmKey n)) (z : Vec n) (f S i : ℕ) (y : Data 190) :
    Prop :=
  y.regs pk = x.regs pk ∧ y.regs pz = x.regs pz ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧
    y.regs len = ks.length ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + i * S ∧
    (∀ a < f, y.mem a = x.mem a) ∧ VecAt w y.mem (y.regs cur) (keysUpTo ks z i) (y.regs frontier)

/-- A step of the loop keeps the invariant. -/
theorem inv_step {w : ℕ} {x : Data 190} {ks : List (AsmKey n)} {z : Vec n} {f S i : ℕ}
    (hi : i < ks.length) {y y' : Data 190} {F F' C' : ℕ} (hy : Inv w x ks z f S i y)
    (hF : y.regs frontier = F) (hFF : F ≤ F') (hFS : F' ≤ F + S)
    (r_pk : y'.regs pk = y.regs pk) (r_pz : y'.regs pz = y.regs pz)
    (r_beta : y'.regs beta = y.regs beta) (r_half : y'.regs half = y.regs half)
    (r_one : y'.regs one = y.regs one) (r_two : y'.regs two = y.regs two)
    (r_three : y'.regs three = y.regs three) (r_zero : y'.regs zero = y.regs zero)
    (r_len : y'.regs len = y.regs len) (r_fr : y'.regs frontier = F') (r_cur : y'.regs cur = C')
    (hmem : ∀ a < F, y'.mem a = y.mem a)
    (hC : VecAt w y'.mem C' (ks[i].eval (keysUpTo ks z i)) F') :
    Inv w x ks z f S (i + 1) y' := by
  obtain ⟨g_pk, g_pz, g_beta, g_half, g_one, g_two, g_three, g_zero, g_len, hF₀, hFi, g_mem,
    -⟩ := hy
  rw [hF] at hF₀ hFi
  refine ⟨r_pk.trans g_pk, r_pz.trans g_pz, r_beta.trans g_beta, r_half.trans g_half,
    r_one.trans g_one, r_two.trans g_two, r_three.trans g_three, r_zero.trans g_zero,
    r_len.trans g_len, by omega, by rw [r_fr, Nat.succ_mul]; omega,
    fun a ha => by rw [hmem a (by omega), g_mem a ha], ?_⟩
  rw [r_cur, r_fr, keysUpTo_succ hi]
  exact hC

set_option maxHeartbeats 8000000 in
/-- **One pending map.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 190) {ks : List (AsmKey n)} {z : Vec n} {f : ℕ}
    (hks : Step4CoW.AsmKeysAt w x.mem (x.regs pk) ks f)
    (hfit : Fits w (f + ks.length * (keysSum ks z + 60))) (y : Data 190)
    (hy : Inv w x ks z f (keysSum ks z + 60) (y.regs ii) y) (hlt : y.regs ii < ks.length) :
    ∃ y', ExecWithin w body y y' (keysSum ks z + 60) ∧
      Inv w x ks z f (keysSum ks z + 60) (y.regs ii + 1) y' ∧ y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hInv := hy
  obtain ⟨g_pk, g_pz, g_beta, g_half, g_one, g_two, g_three, g_zero, g_len, hF₀, hFi, g_mem,
    hcur⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hF, hC] at hcur
  rw [hF] at hF₀ hFi
  obtain ⟨PK, hPK⟩ : ∃ p, x.regs pk = p := ⟨_, rfl⟩
  rw [hPK] at hks
  rw [hPK] at g_pk
  obtain ⟨hks0, hks1, hks2⟩ := hks
  obtain ⟨KP, hKP⟩ : ∃ p, x.mem (PK + 1 + i) = p := ⟨_, rfl⟩
  have hkey : Step4CoW.AsmKeyAt w x.mem KP ks[i] f := by rw [← hKP]; exact hks2 i hlt
  have hyKP : y.mem (PK + 1 + i) = KP := by rw [g_mem _ (by omega), hKP]
  have htle := keyTime_le_keysSum ks z i hlt
  have hiS : i * (keysSum ks z + 60) + (keysSum ks z + 60) ≤
      ks.length * (keysSum ks z + 60) := by
    have := Nat.mul_le_mul_right (keysSum ks z + 60) (show i + 1 ≤ ks.length by omega)
    rw [Nat.succ_mul] at this; exact this
  have hCF : C < F := by have := hcur.1; omega
  have f1 : Fits w (PK + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PK + 1 + i) := hfit.of_le (by omega)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  rcases hki : ks[i] with a | ⟨d, basis, g⟩
  · -- a translation
    rw [hki] at hkey htle
    obtain ⟨hk1, hk0, hka⟩ := hkey
    have hyk0 : y.mem KP = 0 := by rw [g_mem _ (by omega), hk0]
    obtain ⟨A, hA⟩ : ∃ p, x.mem (KP + 1) = p := ⟨_, rfl⟩
    have hyA : y.mem (KP + 1) = A := by rw [g_mem _ (by omega), hA]
    rw [hA] at hka
    have fk : Fits w (KP + 1) := hfit.of_le (by omega)
    have hkt : keyTime (AsmKey.shift a) (keysUpTo ks z i) = VecAddW.time a (keysUpTo ks z i) :=
      rfl
    unfold body
    wram_exec [g_pk, g_one, hi, hyKP, hyk0, g_zero, hyA, hC, g_beta, g_half, hF]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
    have a₁ : x₁.regs (bV VecAddW.pa) = A := by subst hx₁; wram_simp
    have a₂ : x₁.regs (bV VecAddW.pz) = C := by subst hx₁; wram_simp
    have a₃ : x₁.regs (bV VecAddW.beta) = radix w := by subst hx₁; wram_simp
    have a₄ : x₁.regs (bV VecAddW.half) = w / 2 := by subst hx₁; wram_simp
    have a₅ : x₁.regs (bV VecAddW.frontier) = F := by subst hx₁; wram_simp
    have g₁ : ∀ q : Fin 190, 160 ≤ q.val → q ≠ t → q ≠ kp → q ≠ tag → x₁.regs q = y.regs q := by
      intro q hq h₁ h₂ h₃
      have n₁ : q ≠ vPa := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ vPz := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ vBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ vHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ vFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₁; wram_simp
    have hAV : VecAt w (x₁.comap bV).mem ((x₁.comap bV).regs VecAddW.pa) a F := by
      show VecAt w x₁.mem (x₁.regs (bV VecAddW.pa)) a F
      rw [a₁, em₁]
      exact RatVec.vecAt_mono (hka.mono_mem g_mem) hF₀
    have hZV : VecAt w (x₁.comap bV).mem ((x₁.comap bV).regs VecAddW.pz) (keysUpTo ks z i) F := by
      show VecAt w x₁.mem (x₁.regs (bV VecAddW.pz)) _ F
      rw [a₂, em₁]; exact hcur
    wram_call ((VecAddW.exec hw (x₁.comap bV) (a := a) (z := keysUpTo ks z i) (f := F) a₃ a₄ a₅
      hAV hZV (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₁ ⟨hV₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs vFrontier = F' := ⟨_, rfl⟩
    obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs vRes = p := ⟨_, rfl⟩
    have hV₁' : VecAt w y₁.mem R₁ (a + keysUpTo ks z i) F₁ := by rw [← hR₁, ← hF₁]; exact hV₁
    have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
    have hhi₁' : F₁ ≤ F + VecAddW.time a (keysUpTo ks z i) := by rw [← hF₁]; exact hhi₁
    have k₁ : ∀ q : Fin 190, 160 ≤ q.val → q ≠ t → q ≠ kp → q ≠ tag → y₁.regs q = y.regs q :=
      fun q hq h₁ h₂ h₃ => (hout₁ q (natBank_ne _ (le_trans (by norm_num) hq))).trans
        (g₁ q hq h₁ h₂ h₃)
    have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
    have y₁one : y₁.regs one = 1 := by
      rw [k₁ one (by decide) (by decide) (by decide) (by decide), g_one]
    have y₁ii : y₁.regs ii = i := by
      rw [k₁ ii (by decide) (by decide) (by decide) (by decide), hi]
    have r₁ : y₁.regs pk = y.regs pk := k₁ pk (by decide) (by decide) (by decide) (by decide)
    have r₂ : y₁.regs pz = y.regs pz := k₁ pz (by decide) (by decide) (by decide) (by decide)
    have r₃ : y₁.regs beta = y.regs beta := k₁ beta (by decide) (by decide) (by decide) (by decide)
    have r₄ : y₁.regs half = y.regs half := k₁ half (by decide) (by decide) (by decide) (by decide)
    have r₅ : y₁.regs one = y.regs one := k₁ one (by decide) (by decide) (by decide) (by decide)
    have r₆ : y₁.regs two = y.regs two := k₁ two (by decide) (by decide) (by decide) (by decide)
    have r₇ : y₁.regs three = y.regs three :=
      k₁ three (by decide) (by decide) (by decide) (by decide)
    have r₈ : y₁.regs zero = y.regs zero := k₁ zero (by decide) (by decide) (by decide) (by decide)
    have r₉ : y₁.regs len = y.regs len := k₁ len (by decide) (by decide) (by decide) (by decide)
    wram_exec [hR₁, hF₁, y₁one, y₁ii]
    refine ⟨inv_step (F' := F₁) (C' := R₁) hlt hInv hF hlo₁' (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ (fun a ha => ?_) ?_, by wram_simp⟩
    all_goals (try (wram_simp [r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉]; done))
    · wram_simp; exact hm₁ a ha
    · wram_simp; rw [hki]; exact hV₁'
  · -- a label map
    rw [hki] at hkey htle
    obtain ⟨hk3, hk0, hkd, hkb, hkg⟩ := hkey
    have hyk0 : y.mem KP = 1 := by rw [g_mem _ (by omega), hk0]
    obtain ⟨PB, hPB⟩ : ∃ p, x.mem (KP + 2) = p := ⟨_, rfl⟩
    obtain ⟨PG, hPG⟩ : ∃ p, x.mem (KP + 3) = p := ⟨_, rfl⟩
    have hyB : y.mem (KP + 2) = PB := by rw [g_mem _ (by omega), hPB]
    have hyG : y.mem (KP + 3) = PG := by rw [g_mem _ (by omega), hPG]
    rw [hPB] at hkb
    rw [hPG] at hkg
    have hCn : y.mem C = n := hcur.2.1
    have fk2 : Fits w (KP + 2) := hfit.of_le (by omega)
    have fk3 : Fits w (KP + 3) := hfit.of_le (by omega)
    have h3 : Fits w 3 := hfit.of_le (by omega)
    have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
    have fF2 : Fits w (F + 2) := hfit.of_le (by omega)
    have fF3 : Fits w (F + 3) := hfit.of_le (by omega)
    have hnf : Fits w n := hfit.of_le (by have := hcur.1; omega)
    have h10 : (1 : ℕ) ≠ 0 := by omega
    have hkt : keyTime (AsmKey.act d basis g) (keysUpTo ks z i) =
        ActListW.time basis g [keysUpTo ks z i] := rfl
    unfold body
    wram_exec [g_pk, g_one, hi, hyKP, hyk0, g_zero, hF, hCn, hC, g_two, g_three, hyB, hyG,
      g_beta, g_half]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : ∀ a < F, x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
    have hL₁ : VecListAt w x₁.mem F [keysUpTo ks z i].get (F + 3) := by
      refine ⟨by simp, by subst hx₁; wram_simp; rfl, by subst hx₁; wram_simp, fun j => ?_⟩
      have hj : (j : ℕ) = 0 := by
        have h := j.2
        simp only [List.length_singleton] at h
        omega
      have e : x₁.mem (F + 2 + ↑j) = C := by rw [hj]; subst hx₁; wram_simp
      rw [e]
      have hz' : [keysUpTo ks z i].get j = keysUpTo ks z i := by
        rcases j with ⟨_ | _, h⟩
        · rfl
        · simp at h
      rw [hz']
      exact RatVec.vecAt_mono (hcur.mono_mem em₁) (by omega)
    have a₁ : x₁.regs (bA ActListW.pb) = PB := by subst hx₁; wram_simp
    have a₂ : x₁.regs (bA ActListW.pg) = PG := by subst hx₁; wram_simp
    have a₃ : x₁.regs (bA ActListW.pl) = F := by subst hx₁; wram_simp
    have a₄ : x₁.regs (bA ActListW.beta) = radix w := by subst hx₁; wram_simp
    have a₅ : x₁.regs (bA ActListW.half) = w / 2 := by subst hx₁; wram_simp
    have a₆ : x₁.regs (bA ActListW.frontier) = F + 3 := by subst hx₁; wram_simp
    have g₁ : ∀ q : Fin 190, 160 ≤ q.val → q ≠ t → q ≠ kp → q ≠ tag → q ≠ s → q ≠ nn →
        q ≠ frontier → x₁.regs q = y.regs q := by
      intro q hq h₁ h₂ h₃ h₄ h₅ h₆
      have n₁ : q ≠ aPb := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ aPg := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ aPl := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ aBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ aHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₁; wram_simp
    have hbA : VecListAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pb) basis (F + 3) := by
      show VecListAt w x₁.mem (x₁.regs (bA ActListW.pb)) basis (F + 3)
      rw [a₁]
      exact Proj.vecListAt_mono (hkb.mono_mem fun a ha => by rw [em₁ a (by omega), g_mem a ha])
        (by omega)
    have hgA : IntMatTableAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pg) g.1 (F + 3) := by
      show IntMatTableAt w x₁.mem (x₁.regs (bA ActListW.pg)) g.1 (F + 3)
      rw [a₂]
      exact (hkg.mono_mem fun a ha => by rw [em₁ a (by omega), g_mem a ha]).mono (by omega)
    have hLA : VecListAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pl)
        [keysUpTo ks z i].get (F + 3) := by
      show VecListAt w x₁.mem (x₁.regs (bA ActListW.pl)) _ (F + 3)
      rw [a₃]; exact hL₁
    wram_call ((ActListW.exec hw (x₁.comap bA) (basis := basis) (g := g)
      (L := [keysUpTo ks z i]) (f := F + 3) a₄ a₅ a₆ hbA hgA hLA
      (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₁ ⟨hV₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs aFrontier = F' := ⟨_, rfl⟩
    obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs aRes = p := ⟨_, rfl⟩
    have hV₁' : VecListAt w y₁.mem R₁ ([keysUpTo ks z i].map (actF basis g)).get F₁ := by
      rw [← hR₁, ← hF₁]; exact hV₁
    have hlo₁' : F + 3 ≤ F₁ := by rw [← hF₁]; exact hlo₁
    have hhi₁' : F₁ ≤ F + 3 + ActListW.time basis g [keysUpTo ks z i] := by
      rw [← hF₁]; exact hhi₁
    have k₁ : ∀ q : Fin 190, 160 ≤ q.val → q ≠ t → q ≠ kp → q ≠ tag → q ≠ s → q ≠ nn →
        q ≠ frontier → y₁.regs q = y.regs q :=
      fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => (hout₁ q (natBank_ne _ hq)).trans (g₁ q hq h₁ h₂ h₃ h₄ h₅ h₆)
    have hm₁ : ∀ a < F + 3, y₁.mem a = x₁.mem a := hmem₁
    have y₁one : y₁.regs one = 1 := by
      rw [k₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), g_one]
    have y₁two : y₁.regs two = 2 := by
      rw [k₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), g_two]
    have y₁ii : y₁.regs ii = i := by
      rw [k₁ ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hi]
    have hR2 : R₁ + 1 + 1 < F₁ := by have := hV₁'.1; simp at this; omega
    obtain ⟨Q, hQ⟩ : ∃ q, y₁.mem (R₁ + 2) = q := ⟨_, rfl⟩
    have hVQ : VecAt w y₁.mem Q (actF basis g (keysUpTo ks z i)) F₁ := by
      have h := hV₁'.2.2.2 ⟨0, by simp⟩
      rw [← hQ]
      simpa using h
    have fR : Fits w (R₁ + 2) := hfit.of_le (by omega)
    have r₁ : y₁.regs pk = y.regs pk := k₁ pk (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have r₂ : y₁.regs pz = y.regs pz := k₁ pz (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have r₃ : y₁.regs beta = y.regs beta := k₁ beta (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have r₄ : y₁.regs half = y.regs half := k₁ half (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have r₅ : y₁.regs one = y.regs one := k₁ one (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have r₆ : y₁.regs two = y.regs two := k₁ two (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have r₇ : y₁.regs three = y.regs three := k₁ three (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have r₈ : y₁.regs zero = y.regs zero := k₁ zero (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have r₉ : y₁.regs len = y.regs len := k₁ len (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    wram_exec [hR₁, y₁two, hQ, hF₁, y₁one, y₁ii]
    refine ⟨inv_step (F' := F₁) (C' := Q) hlt hInv hF (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ (fun a ha => ?_) ?_, by wram_simp⟩
    all_goals (try (wram_simp [r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉]; done))
    · wram_simp; rw [hm₁ a (by omega), em₁ a ha]
    · wram_simp; rw [hki]; exact hVQ

set_option maxHeartbeats 4000000 in
/-- **The pending maps on the word RAM.** For `w ≥ 2`, pending maps `ks` at `pk`
(`Step4CoW.AsmKeysAt`) and a label `z` at `pz` (`VecAt`), below the frontier `f`, with
`f + time ks z` fitting a word, the program leaves `asmKeys ks z` (`VecAt`) at `res`, within
`time ks z` instructions; in the shape `CitedRun` (`pk`, `pz`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 190) {ks : List (AsmKey n)} {z : Vec n} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hks : Step4CoW.AsmKeysAt w x.mem (x.regs pk) ks f) (hz : VecAt w x.mem (x.regs pz) z f)
    (hfit : Fits w (f + time ks z)) :
    CitedRun w program x frontier [pk, pz, beta, half] f (time ks z) fun y =>
      VecAt w y.mem (y.regs res) (asmKeys ks z) (y.regs frontier) := by
  obtain ⟨PK, hPK⟩ : ∃ p, x.regs pk = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  have hks' := hks
  rw [hPK] at hks'
  have hkl : x.mem PK = ks.length := hks'.2.1
  have htm : time ks z = ks.length * (keysSum ks z + 62) + 20 := rfl
  have hB : ks.length * (keysSum ks z + 60 + 2) = ks.length * (keysSum ks z + 62) := by ring
  have hB' : ks.length * (keysSum ks z + 60) ≤ ks.length * (keysSum ks z + 62) :=
    Nat.mul_le_mul_left _ (by omega)
  have hfitS : Fits w (f + ks.length * (keysSum ks z + 60)) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have h0 : Fits w 0 := h1.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPK, hkl, hPZ]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : Inv w x ks z f (keysSum ks z + 60) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_⟩
    all_goals (try (wram_simp [hbeta, hhalf]; done))
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; rw [keysUpTo_zero, hf, ← hPZ]; exact hz
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := ks.length) (body := body) (Inv w x ks z f (keysSum ks z + 60))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1) (body_exec hw x hks hfitS) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pk, g_pz, g_beta, g_half, -, -, -, -, -, hlo₂, hhi₂, g_mem₂, hcur₂⟩ := hPy
  rw [keysUpTo_length] at hcur₂
  wram_exec
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact g_mem₂ a ha,
    fun q hq => ?_⟩
  · wram_simp; exact hcur₂
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · wram_simp; exact g_pk
    · wram_simp; exact g_pz
    · wram_simp; rw [g_beta, hbeta]
    · wram_simp; rw [g_half, hhalf]

end AsmKeysW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
