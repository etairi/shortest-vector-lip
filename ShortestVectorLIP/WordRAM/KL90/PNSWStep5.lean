import ShortestVectorLIP.WordRAM.KL90.PNSWRest
import ShortestVectorLIP.WordRAM.KL90.PNSWFirstOut
import ShortestVectorLIP.WordRAM.KL90.StabRelW
import ShortestVectorLIP.WordRAM.Groups.SocleFactors

/-!
# [KL90] stage W4 on the word RAM: Step 5 of a round of Luks's simplicity test

Step 5 of a round (`Algorithm/KL90/PNSRound.lean`, `step5`, Luk87, p. 95: "`x :=` any point; for
all `y, z, w`: `H := ⟨G_{xy}, G_{zw}⟩`; if `H ≠ G` then TEST_ACTION(`G/H`)"), at `x = 0`
(`step5F`), for a TEST_ACTION code `A` on cosets (`TestActCode O permRep permListRep
(fun H => cosetRel O H)`) and a membership code `C`. No result of the paper is proved here.

## Level F

* `length_flatMap_const`, `getElem?_flatMap_const` (blocks of constant length);
  `length_triples`, `getElem_triples`: the entry `t < k³` of `triples k` is
  `(t / k², (t / k) % k, t % k)`.
* `ptStabGens_eq_perms`: `ptStabGens O T βs = (pstabChain O T βs).perms`.

## Programs

* `Step5HW C` (`32 + StabEqW.bk C` registers; `pT 0, nn 1, beta 2, half 3, frontier 4, res 5,
  pts 6`): from two word arrays of two points each at `pts` and `pts + 2`, the two stabilizer chains
  (`PStabW`) and the concatenation of their generators (`PermListAppendW`), i.e. `step5H O T x p`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section LevelF

theorem length_flatMap_const {α β : Type*} (f : α → List β) {c : ℕ}
    (hc : ∀ a, (f a).length = c) : ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hc, length_flatMap_const f hc l, List.length_cons,
      Nat.succ_mul]
    omega

theorem getElem?_flatMap_const {α β : Type*} (f : α → List β) {c : ℕ}
    (hc : ∀ a, (f a).length = c) (hc0 : 0 < c) :
    ∀ (l : List α) (i : ℕ), (l.flatMap f)[i]? = l[i / c]?.bind fun a => (f a)[i % c]?
  | [], i => by simp
  | a :: l, i => by
    rw [List.flatMap_cons]
    by_cases hi : i < c
    · rw [List.getElem?_append_left (by rw [hc]; exact hi), Nat.div_eq_of_lt hi,
        Nat.mod_eq_of_lt hi]
      simp
    · have hci : c ≤ i := by omega
      rw [List.getElem?_append_right (by rw [hc]; exact hci), hc,
        getElem?_flatMap_const f hc hc0 l (i - c), Nat.div_eq_sub_div hc0 hci,
        Nat.mod_eq_sub_mod hci]
      simp

theorem length_triples (k : ℕ) : (triples k).length = k * k * k := by
  unfold triples
  rw [length_flatMap_const (c := k * k) _ (fun _ => by
    rw [length_flatMap_const (c := k) _ (fun _ => by simp)]; simp)]
  simp [Nat.mul_assoc]

/-- The entry `t` of `triples k`: `(t / k² mod k, t / k mod k, t mod k)`. -/
def tripleAt {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k × Fin k × Fin k :=
  (⟨t / (k * k) % k, Nat.mod_lt _ hk⟩, ⟨t / k % k, Nat.mod_lt _ hk⟩, ⟨t % k, Nat.mod_lt _ hk⟩)

theorem getElem?_triples {k t : ℕ} (hk : 0 < k) (ht : t < k * k * k) :
    (triples k)[t]? = some (tripleAt hk t) := by
  have hkk : 0 < k * k := Nat.mul_pos hk hk
  have hq : t / (k * k) < k := by
    rw [Nat.div_lt_iff_lt_mul hkk, Nat.mul_comm]; simpa [Nat.mul_assoc] using ht
  have hr1 : t / k % k < k := Nat.mod_lt _ hk
  have hr2 : t % k < k := Nat.mod_lt _ hk
  unfold triples
  rw [getElem?_flatMap_const _ (c := k * k) (fun _ => by
    rw [length_flatMap_const (c := k) _ (fun _ => by simp)]; simp) hkk]
  rw [List.getElem?_eq_getElem (by simpa using hq)]
  simp only [Option.bind_some, List.getElem_finRange]
  rw [getElem?_flatMap_const _ (c := k) (fun _ => by simp) hk, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod, List.getElem?_eq_getElem (by simpa using hr1)]
  simp only [Option.bind_some, List.getElem_finRange, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using hr2)]
  simp [tripleAt, Nat.mod_eq_of_lt hq]

theorem getElem_triples {k t : ℕ} (hk : 0 < k) (ht : t < (triples k).length) :
    (triples k)[t] = tripleAt hk t := by
  have ht' : t < k * k * k := by rw [← length_triples k]; exact ht
  have h := getElem?_triples hk ht'
  rw [List.getElem?_eq_getElem ht] at h
  exact Option.some.inj h

variable {O : MembershipOracle} {k : ℕ}

/-- The pointwise stabilizers through the stabilizer chain. -/
theorem ptStabGens_eq_perms (T : List (Equiv.Perm (Fin k))) (βs : List (Fin k)) :
    ptStabGens O T βs = (PermGroup.pstabChain O T βs).perms :=
  PermGroup.map_fst_pstab O T βs

theorem step5F_of_two_le {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : 2 ≤ k) :
    step5F O thr T = firstOut (step5Cand O thr T ⟨0, by omega⟩) (triples k) := by
  simp only [step5F, dite_eq_left h]
  rfl

theorem step5F_of_lt {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : ¬2 ≤ k) :
    step5F O thr T = .pass := by
  simp only [step5F, dite_eq_right h]

theorem step5H_eq (T : List (Equiv.Perm (Fin k))) (x : Fin k) (p : Fin k × Fin k × Fin k) :
    step5H O T x p = (PermGroup.pstabChain O T [x, p.1]).perms ++
      (PermGroup.pstabChain O T [p.2.1, p.2.2]).perms := by
  rw [step5H, ptStabGens_eq_perms, ptStabGens_eq_perms]

theorem step5Cand_of_sub {thr : ℕ} {T : List (Equiv.Perm (Fin k))} {x : Fin k}
    {p : Fin k × Fin k × Fin k} (h : subB O T (step5H O T x p) = true) :
    step5Cand O thr T x p = .pass := by
  simp [step5Cand, h]

theorem step5Cand_of_not_sub {thr : ℕ} {T : List (Equiv.Perm (Fin k))} {x : Fin k}
    {p : Fin k × Fin k × Fin k} (h : subB O T (step5H O T x p) = false) :
    step5Cand O thr T x p =
      testAction O thr (cosetRel O (step5H O T x p)) T 1 (k * k) := by
  simp [step5Cand, h]

end LevelF

/-! ### `Step5HW`: the generators of `H = ⟨G_{xy}, G_{zw}⟩` -/

namespace Step5HW

variable {O : MembershipOracle}

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the generators of `H`. -/
abbrev res : Fin (32 + M) := ⟨5, by omega⟩
/-- Input: the word array `[x, y, z, w]` (kept). -/
abbrev pts : Fin (32 + M) := ⟨6, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨8, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨9, by omega⟩
/-- The generators of `G_{xy}`. -/
abbrev gA : Fin (32 + M) := ⟨10, by omega⟩
/-- The generators of `G_{zw}`. -/
abbrev gB : Fin (32 + M) := ⟨11, by omega⟩

end Regs

/-- The bank of `PermListAppendW` (at `32`). -/
def abank (C : MembershipCode O) (j : Fin 12) : Fin (32 + StabEqW.bk C) :=
  ⟨32 + j.val, by have := j.2; unfold StabEqW.bk; omega⟩

theorem abank_injective (C : MembershipCode O) : (abank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem abank_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (32 + StabEqW.bk C))
    (hi : i.val < 32) : abank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

section BRegs

variable {C : MembershipCode O}

/-- `PStabW.pS`. -/
abbrev q0 : Fin (32 + StabEqW.bk C) := ⟨32, by unfold StabEqW.bk; omega⟩
/-- `PStabW.nn`. -/
abbrev q1 : Fin (32 + StabEqW.bk C) := ⟨33, by unfold StabEqW.bk; omega⟩
/-- `PStabW.beta`. -/
abbrev q2 : Fin (32 + StabEqW.bk C) := ⟨34, by unfold StabEqW.bk; omega⟩
/-- `PStabW.half`. -/
abbrev q3 : Fin (32 + StabEqW.bk C) := ⟨35, by unfold StabEqW.bk; omega⟩
/-- `PStabW.frontier`. -/
abbrev q4 : Fin (32 + StabEqW.bk C) := ⟨36, by unfold StabEqW.bk; omega⟩
/-- `PStabW.res`. -/
abbrev q5 : Fin (32 + StabEqW.bk C) := ⟨37, by unfold StabEqW.bk; omega⟩
/-- `PStabW.pts`. -/
abbrev q6 : Fin (32 + StabEqW.bk C) := ⟨38, by unfold StabEqW.bk; omega⟩
/-- `PStabW.np`. -/
abbrev q7 : Fin (32 + StabEqW.bk C) := ⟨39, by unfold StabEqW.bk; omega⟩
/-- `PermListAppendW.pa`. -/
abbrev a0 : Fin (32 + StabEqW.bk C) := abank C PermListAppendW.pa
/-- `PermListAppendW.pb`. -/
abbrev a1 : Fin (32 + StabEqW.bk C) := abank C PermListAppendW.pb
/-- `PermListAppendW.frontier`. -/
abbrev a2 : Fin (32 + StabEqW.bk C) := abank C PermListAppendW.frontier
/-- `PermListAppendW.res`. -/
abbrev a3 : Fin (32 + StabEqW.bk C) := abank C PermListAppendW.res

end BRegs

variable (C : MembershipCode O)

/-- **The generators of `H`**: the two stabilizer chains and the concatenation. -/
def program : Code .standard (32 + StabEqW.bk C) := ram[
  one ← #1; two ← #2;
  q0 ← pT; q1 ← nn; q2 ← beta; q3 ← half; q4 ← frontier; q6 ← pts; q7 ← two;
  ⟪(PStabW.program C).rename (StabEqW.pbank C)⟫; t ← q5; frontier ← q4; t ← t + one; gA ← *t;
  t ← pts + two;
  q0 ← pT; q1 ← nn; q2 ← beta; q3 ← half; q4 ← frontier; q6 ← t; q7 ← two;
  ⟪(PStabW.program C).rename (StabEqW.pbank C)⟫; t ← q5; frontier ← q4; t ← t + one; gB ← *t;
  a0 ← gA; a1 ← gB; a2 ← frontier; ⟪PermListAppendW.program.rename (abank C)⟫;
  res ← a3; frontier ← a2 ]

/-- **The instruction bound** for degree `N` and `s` generators (it also bounds the cells). -/
def time (N s : ℕ) : ℕ :=
  2 * (PStabW.time C N s 2 + PStabW.alloc C N s 2) + PermListAppendW.time (N * N) (N * N) +
    2 * (N * N) + 40

theorem time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : time C N s ≤ time C N' s' := by
  unfold time
  have h1 := PStabW.time_mono' (C := C) hN hs (le_refl 2)
  have h2 := PStabW.alloc_mono' (C := C) hN hs (le_refl 2)
  have h3 : N * N ≤ N' * N' := Nat.mul_le_mul hN hN
  unfold PermListAppendW.time
  omega

set_option maxHeartbeats 16000000 in
/-- **The generators of `H = ⟨G_{xy}, G_{zw}⟩` on the word RAM.** With the generators `T` at
`pT`, the points `βa` and `βb` (two each) as word arrays at `P = pts` and `P + 2`, all below the
frontier `f`, the program writes `(pstabChain O T βa).perms ++ (pstabChain O T βb).perms` at the
address in `res`, within `time C N |T|` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + StabEqW.bk C)) {N f P : ℕ}
    {T : List (Equiv.Perm (Fin N))} {βa βb : List (Fin N)} (hka : βa.length = 2)
    (hkb : βb.length = 2) (hf : x.regs frontier = f) (hnn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hpts : x.regs pts = P)
    (ha : WordsAt x.mem P (βa.map Fin.val) f) (hb : WordsAt x.mem (P + 2) (βb.map Fin.val) f)
    (hfit : Fits w (f + time C N T.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N T.length) ∧
      PermListAt w y.mem (y.regs res)
        ((PermGroup.pstabChain O T βa).perms ++ (PermGroup.pstabChain O T βb).perms)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time C N T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → q ≠ res → q ≠ frontier → q ≠ one →
        q ≠ two → q ≠ t → q ≠ gA → q ≠ gB → y.regs q = x.regs q := by
  obtain ⟨PT, hPT⟩ : ∃ v, PStabW.time C N T.length 2 = v := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ v, PStabW.alloc C N T.length 2 = v := ⟨_, rfl⟩
  have htime : time C N T.length = 2 * (PT + PA) + PermListAppendW.time (N * N) (N * N) +
      2 * (N * N) + 40 := by unfold time; rw [hPT, hPA]
  rw [htime] at hfit ⊢
  have hapt : PermListAppendW.time (N * N) (N * N) = 7 * (N * N + N * N) + 18 := rfl
  rw [hapt] at hfit ⊢
  have hPf : P + 2 + 2 ≤ f := by have := hb.1; rw [List.length_map, hkb] at this; omega
  have f1' : Fits w 1 := hfit.of_le (by omega)
  have f2' : Fits w 2 := hfit.of_le (by omega)
  have fP2 : Fits w (P + 2) := hfit.of_le (by omega)
  unfold program
  refine WP.exists_execWithin ?_
  wram_exec [hf]
  -- the first stabilizer chain
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → q ≠ one → q ≠ two →
      y₁.regs q = x.regs q := by
    intro q hq e1 e2
    have : q ≠ q0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have : q ≠ q1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have : q ≠ q2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have : q ≠ q3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have : q ≠ q4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have : q ≠ q6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have : q ≠ q7 := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    subst hy₁; wram_simp
  wram_call (PStabW.exec C hw (y₁.comap (StabEqW.pbank C)) (N := N) (f := f) (P := P)
      (S := T) (βs := βa)
      (by show y₁.regs q4 = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs q1 = N; subst hy₁; wram_simp [hnn])
      (by show y₁.regs q2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs q3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs q0) T f
          have e : y₁.regs q0 = x.regs pT := by subst hy₁; wram_simp
          rw [em₁, e]; exact hT)
      (by show y₁.regs q6 = P; subst hy₁; wram_simp [hpts])
      (by show y₁.regs q7 = βa.length; subst hy₁; wram_simp [hka])
      (by show WordsAt y₁.mem P _ f; rw [em₁]; exact ha)
      (by rw [hka, hPA]; exact hfit.of_le (by omega)))
    renamed (StabEqW.pbank_injective C) with y₂ ⟨⟨hst₂, hlo₂, hfr₂, hmem₂, -, -, -, -, -, -⟩,
      hout₂⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₂.regs q5 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs q4 = v := ⟨_, rfl⟩
  have hst₂' : StabChainAt w y₂.mem R₁ (PermGroup.pstabChain O T βa) F₁ := by
    rw [← hR₁, ← hF₁]; exact hst₂
  have hF₁hi : F₁ ≤ f + PA := by rw [← hF₁, ← hPA, ← hka]; exact hfr₂
  have hR₁lo : f ≤ R₁ := by rw [← hR₁]; exact hlo₂
  have hR₁F : R₁ + 3 < F₁ := hst₂'.1
  have k₂ : ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => StabEqW.pbank_ne C j q hq
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by simp)]; subst hy₁; wram_simp
  have y₂pT : y₂.regs pT = x.regs pT := by
    rw [k₂ pT (by simp), s₁ pT (by simp) (by simp) (by simp)]
  have y₂pts : y₂.regs pts = P := by
    rw [k₂ pts (by simp), s₁ pts (by simp) (by simp) (by simp), hpts]
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by simp), s₁ nn (by simp) (by simp) (by simp), hnn]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp), s₁ beta (by simp) (by simp) (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp), s₁ half (by simp) (by simp) (by simp), hhalf]
  have fR₁ : Fits w (R₁ + 1) := hfit.of_le (by omega)
  have hGA := hst₂'.2.2.1
  wram_exec [hR₁, hF₁, y₂one, y₂two, y₂pT, y₂pts, y₂nn, y₂beta, y₂half]
  -- the second stabilizer chain
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [em₃, m₂ a ha]
  have s₃ : ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → q ≠ t → q ≠ frontier → q ≠ gA →
      y₃.regs q = y₂.regs q := by
    intro q hq e1 e2 e3
    have : q ≠ q0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have : q ≠ q1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have : q ≠ q2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have : q ≠ q3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have : q ≠ q4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have : q ≠ q6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have : q ≠ q7 := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    subst hy₃; wram_simp
  wram_call (PStabW.exec C hw (y₃.comap (StabEqW.pbank C)) (N := N) (f := F₁) (P := P + 2)
      (S := T) (βs := βb)
      (by show y₃.regs q4 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs q1 = N; subst hy₃; wram_simp)
      (by show y₃.regs q2 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs q3 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs q0) T F₁
          have e : y₃.regs q0 = x.regs pT := by subst hy₃; wram_simp
          rw [e]; exact (hT.mono_mem m₃).mono (by omega))
      (by show y₃.regs q6 = P + 2; subst hy₃; wram_simp)
      (by show y₃.regs q7 = βb.length; subst hy₃; wram_simp [hkb])
      (by show WordsAt y₃.mem (P + 2) _ F₁; exact (hb.mono_mem m₃).mono (by omega))
      (by rw [hkb, hPA]; exact hfit.of_le (by omega)))
    renamed (StabEqW.pbank_injective C) with y₄ ⟨⟨hst₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -⟩,
      hout₄⟩
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₄.regs q5 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs q4 = v := ⟨_, rfl⟩
  have hst₄' : StabChainAt w y₄.mem R₂ (PermGroup.pstabChain O T βb) F₂ := by
    rw [← hR₂, ← hF₂]; exact hst₄
  have hF₂hi : F₂ ≤ F₁ + PA := by rw [← hF₂, ← hPA, ← hkb]; exact hfr₄
  have hR₂lo : F₁ ≤ R₂ := by rw [← hR₂]; exact hlo₄
  have hR₂F : R₂ + 3 < F₂ := hst₄'.1
  have k₄ : ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => StabEqW.pbank_ne C j q hq
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₃; wram_simp [y₂one]
  have y₄gA : y₄.regs gA = y₂.mem (R₁ + 1) := by rw [k₄ gA (by simp)]; subst hy₃; wram_simp
  have fR₂ : Fits w (R₂ + 1) := hfit.of_le (by omega)
  obtain ⟨GA, hGAv⟩ : ∃ v, y₂.mem (R₁ + 1) = v := ⟨_, rfl⟩
  obtain ⟨GB, hGBv⟩ : ∃ v, y₄.mem (R₂ + 1) = v := ⟨_, rfl⟩
  rw [hGAv] at hGA y₄gA
  have hGB := hst₄'.2.2.1
  rw [hGBv] at hGB
  have hA₄ : PermListAt w y₄.mem GA (PermGroup.pstabChain O T βa).perms F₂ :=
    (hGA.mono_mem m₄).mono (by omega)
  have hlA := RemRadF.length_perms_pstabChain_le O T βa
  have hlB := RemRadF.length_perms_pstabChain_le O T βb
  wram_exec [hR₂, hF₂, y₄one, y₄gA, hGBv]
  -- the concatenation
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, hres₆, hcat₆, hfr₆, hmem₆, -, -, hframe₆⟩ :=
    PermListAppendW.exec_rename (abank C) (abank_injective C) y₅ (f := F₂)
      (l₁ := (PermGroup.pstabChain O T βa).perms) (l₂ := (PermGroup.pstabChain O T βb).perms)
      (by show y₅.regs a2 = F₂; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs a0) _ F₂; rw [em₅]; subst hy₅; wram_simp
          exact hA₄)
      (by show PermListAt w y₅.mem (y₅.regs a1) _ F₂; rw [em₅]; subst hy₅; wram_simp
          exact hGB)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hframe₆ q fun j => abank_ne C j q hq
  have s₅ : ∀ q : Fin (32 + StabEqW.bk C), q.val < 32 → q ≠ t → q ≠ frontier → q ≠ gB →
      y₅.regs q = y₄.regs q := by
    intro q hq e1 e2 e3
    have : ∀ j, abank C j ≠ q := fun j => abank_ne C j q hq
    subst hy₅; wram_simp
  have hres₆' : y₆.regs a3 = F₂ := hres₆
  have hfr₆' : y₆.regs a2 = F₂ + 1 + (PermGroup.pstabChain O T βa).perms.length +
      (PermGroup.pstabChain O T βb).perms.length := hfr₆
  wram_exec [hres₆', hfr₆']
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq e1 e2 e3 e4 e5 e6 e7 => ?_⟩
  · rw [hka, hkb, hPT]; unfold PermListAppendW.time; omega
  · wram_simp
    rw [← hfr₆']; exact hcat₆
  · wram_simp
    rw [hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha]
  · wram_simp
    rw [k₆ q hq, s₅ q hq e5 e2 e7, k₄ q hq, s₃ q hq e5 e2 e6, k₂ q hq, s₁ q hq e3 e4]

end Step5HW

/-! ### Step 5 -/

/-- The TEST_ACTION codes on cosets. -/
abbrev CosetTestCode (O : MembershipOracle) : Type :=
  TestActCode O permRep permListRep (fun H => KL90.cosetRel O H)

namespace PnsStep5W

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (A : CosetTestCode O) : ℕ := max (32 + StabEqW.bk C) A.r

theorem le_KB_h (C : MembershipCode O) (A : CosetTestCode O) : 32 + StabEqW.bk C ≤ KB C A :=
  le_max_left _ _
theorem le_KB_u (C : MembershipCode O) (A : CosetTestCode O) : C.r + 16 ≤ KB C A :=
  le_trans (by have := StabEqW.le_bk C; omega) (le_KB_h C A)
theorem le_KB_o (C : MembershipCode O) (A : CosetTestCode O) : 12 ≤ KB C A :=
  le_trans (by unfold StabEqW.bk; omega) (le_KB_h C A)
theorem le_KB_a (C : MembershipCode O) (A : CosetTestCode O) : A.r ≤ KB C A := le_max_right _ _

/-- The bank at `48`. -/
def gB {M r : ℕ} (hr : r ≤ M) (j : Fin r) : Fin (48 + M) := ⟨48 + j.val, by have := j.2; omega⟩

theorem gB_injective {M r : ℕ} (hr : r ≤ M) : (gB hr).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [gB] at this; exact Fin.ext (by omega)

theorem gB_ne {M r : ℕ} (hr : r ≤ M) (j : Fin r) (i : Fin (48 + M)) (hi : i.val < 48) :
    gB hr j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [gB] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (48 + M) := ⟨0, by omega⟩
/-- Input: the degree `k` (kept). -/
abbrev nn : Fin (48 + M) := ⟨1, by omega⟩
/-- Input: the threshold (kept). -/
abbrev thr : Fin (48 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (48 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (48 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (48 + M) := ⟨5, by omega⟩
/-- Output: the tag. -/
abbrev tag : Fin (48 + M) := ⟨6, by omega⟩
/-- Output: the degree of a smaller action. -/
abbrev deg : Fin (48 + M) := ⟨7, by omega⟩
/-- Output: the list. -/
abbrev res : Fin (48 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (48 + M) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (48 + M) := ⟨10, by omega⟩
/-- The index `t` of the triple. -/
abbrev idx : Fin (48 + M) := ⟨11, by omega⟩
/-- `1` after a decisive outcome. -/
abbrev done : Fin (48 + M) := ⟨12, by omega⟩
/-- `k²`. -/
abbrev kk : Fin (48 + M) := ⟨13, by omega⟩
/-- `k³`. -/
abbrev k3 : Fin (48 + M) := ⟨14, by omega⟩
/-- `y`. -/
abbrev yy : Fin (48 + M) := ⟨15, by omega⟩
/-- `z`. -/
abbrev zz : Fin (48 + M) := ⟨16, by omega⟩
/-- `w`. -/
abbrev ww : Fin (48 + M) := ⟨17, by omega⟩
/-- The word array `[0, y, z, w]`. -/
abbrev pts : Fin (48 + M) := ⟨18, by omega⟩
/-- The generators of `H`. -/
abbrev pH : Fin (48 + M) := ⟨19, by omega⟩
/-- The flag of `⟨T⟩ ≤ H`. -/
abbrev fl : Fin (48 + M) := ⟨20, by omega⟩
/-- The identity. -/
abbrev pI : Fin (48 + M) := ⟨21, by omega⟩
/-- Scratch. -/
abbrev t : Fin (48 + M) := ⟨22, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {A : CosetTestCode O}

/-- `Step5HW.pT`. -/
abbrev h0 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.pT
/-- `Step5HW.nn`. -/
abbrev h1 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.nn
/-- `Step5HW.beta`. -/
abbrev h2 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.beta
/-- `Step5HW.half`. -/
abbrev h3 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.half
/-- `Step5HW.frontier`. -/
abbrev h4 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.frontier
/-- `Step5HW.res`. -/
abbrev h5 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.res
/-- `Step5HW.pts`. -/
abbrev h6 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.pts
/-- `SubBW.pS`. -/
abbrev uS : Fin (48 + KB C A) := gB (le_KB_u C A) SubBW.pS
/-- `SubBW.pT`. -/
abbrev uT : Fin (48 + KB C A) := gB (le_KB_u C A) SubBW.pT
/-- `SubBW.beta`. -/
abbrev uBeta : Fin (48 + KB C A) := gB (le_KB_u C A) SubBW.beta
/-- `SubBW.half`. -/
abbrev uHalf : Fin (48 + KB C A) := gB (le_KB_u C A) SubBW.half
/-- `SubBW.frontier`. -/
abbrev uFr : Fin (48 + KB C A) := gB (le_KB_u C A) SubBW.frontier
/-- `SubBW.flag`. -/
abbrev uFlag : Fin (48 + KB C A) := gB (le_KB_u C A) SubBW.flag
/-- `PermOne.n`. -/
abbrev oN : Fin (48 + KB C A) := gB (le_KB_o C A) PermOne.n
/-- `PermOne.frontier`. -/
abbrev oFr : Fin (48 + KB C A) := gB (le_KB_o C A) PermOne.frontier
/-- `PermOne.res`. -/
abbrev oRes : Fin (48 + KB C A) := gB (le_KB_o C A) PermOne.res
/-- `A.tag`. -/
abbrev aTag : Fin (48 + KB C A) := gB (le_KB_a C A) A.tag
/-- `A.deg`. -/
abbrev aDeg : Fin (48 + KB C A) := gB (le_KB_a C A) A.deg
/-- `A.res`. -/
abbrev aRes : Fin (48 + KB C A) := gB (le_KB_a C A) A.res
/-- `A.frontier`. -/
abbrev aFr : Fin (48 + KB C A) := gB (le_KB_a C A) A.frontier

end BRegs

variable (C : MembershipCode O) (A : CosetTestCode O)

/-- **One triple `t = idx`**: the generators of `H`, the test `⟨T⟩ ≤ H`, and TEST_ACTION on the
cosets of `H` from the identity if `H ≠ G`. -/
def cand : Code .standard (48 + KB C A) := ram[
  yy ← idx / kk; yy ← yy % nn; zz ← idx / nn; zz ← zz % nn; ww ← idx % nn;
  pts ← frontier; *pts ← zero; t ← pts + one; *t ← yy; t ← t + one; *t ← zz; t ← t + one;
  *t ← ww; frontier ← t + one;
  h0 ← pT; h1 ← nn; h2 ← beta; h3 ← half; h4 ← frontier; h6 ← pts;
  ⟪(Step5HW.program C).rename (gB (le_KB_h C A))⟫; pH ← h5; frontier ← h4;
  uS ← pT; uT ← pH; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪(SubBW.program C).rename (gB (le_KB_u C A))⟫; fl ← uFlag;
  if fl = one then [ tag ← zero ] else [
    oN ← nn; oFr ← frontier; ⟪PermOne.program.rename (gB (le_KB_o C A))⟫; pI ← oRes;
    frontier ← oFr;
    ⟪TestCallW.code A (gB (le_KB_a C A)) pT pH pI nn thr kk beta half frontier⟫;
    tag ← aTag; deg ← aDeg; res ← aRes; frontier ← aFr ] ]

/-- **Step 5** (`step5F O thr T`). -/
def code : Code .standard (48 + KB C A) := ram[
  one ← #1; zero ← #0; tag ← zero; t ← #2;
  if nn < t then [ tag ← zero ] else [
    kk ← nn * nn; k3 ← kk * nn; idx ← #0; done ← #0;
    ⟪FoLoopW.loop (cand C A) idx k3 done tag zero one⟫ ] ]

/-- The instruction bound of one triple. -/
def candTime (k s : ℕ) : ℕ :=
  Step5HW.time C k s + SubBW.time C k s (2 * (k * k)) + citedPolyBound C.c (k + 2 * (k * k)) +
    PermOne.time k + PermOne.alloc k + A.time k s (2 * (k * k)) 0 (k * k) + 60

/-- **The instruction bound** of Step 5 (degree `k`, `s` generators). -/
def time (k s : ℕ) : ℕ := k * k * k * (candTime C A k s + 8) + k * k * k + 40

theorem candTime_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    candTime C A k s ≤ candTime C A k' s' := by
  unfold candTime
  have e1 : k * k ≤ k' * k' := Nat.mul_le_mul hk hk
  have h1 := Step5HW.time_mono C hk hs
  have h2 := SubBW.time_mono C hk hs (show 2 * (k * k) ≤ 2 * (k' * k') by omega)
  have h3 := membership_citedPolyBound_le C.c (show k + 2 * (k * k) ≤ k' + 2 * (k' * k') by omega)
  have h4 := A.time_mono hk hs (show 2 * (k * k) ≤ 2 * (k' * k') by omega) (le_refl 0) e1
  unfold PermOne.time PermOne.alloc
  omega

theorem time_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') : time C A k s ≤ time C A k' s' := by
  unfold time
  have h1 := candTime_mono C A hk hs
  have e3 : k * k * k ≤ k' * k' * k' := Nat.mul_le_mul (Nat.mul_le_mul hk hk) hk
  have h2 : k * k * k * (candTime C A k s + 8) ≤ k' * k' * k' * (candTime C A k' s' + 8) :=
    Nat.mul_le_mul e3 (by omega)
  omega

/-- The invariant of the loop: the inputs and memory below the initial frontier. -/
def Q5 {M : ℕ} (w k h PT f : ℕ) (m₀ : ℕ → ℕ) (y : Data (48 + M)) : Prop :=
  y.regs pT = PT ∧ y.regs nn = k ∧ y.regs thr = h ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs kk = k * k ∧ y.regs k3 = k * k * k ∧ ∀ a < f, y.mem a = m₀ a

theorem q5_frame {M w k h PT f : ℕ} {m₀ : ℕ → ℕ} (y z : Data (48 + M))
    (hy : Q5 w k h PT f m₀ y) (hm : z.mem = y.mem)
    (hr : ∀ q, q ≠ idx → q ≠ done → z.regs q = y.regs q) : Q5 w k h PT f m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy
  refine ⟨(hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h1,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h2,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h3,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h4,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h5,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h6,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h7, fun a ha => ?_⟩
  rw [hm]; exact h8 a ha

section Cand

variable (C : MembershipCode O) (A : CosetTestCode O)

set_option maxHeartbeats 32000000 in
/-- **One triple.** -/
theorem cand_exec {w : ℕ} (hw : 2 ≤ w) {k h PT f₀ : ℕ} {T : List (Equiv.Perm (Fin k))}
    {m₀ : ℕ → ℕ} (hT : PermListAt w m₀ PT T f₀) (hk0 : 0 < k) {j : ℕ} (hj : j < k * k * k)
    (hk3 : Fits w (k * k * k)) (y : Data (48 + KB C A)) (hQ : Q5 w k h PT f₀ m₀ y)
    (hidx : y.regs idx = j) (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (hdone : y.regs done = 0) (hlo : f₀ ≤ y.regs frontier)
    (hfit : Fits w (y.regs frontier + candTime C A k T.length)) :
    ∃ z, ExecWithin w (cand C A) y z (candTime C A k T.length) ∧ Q5 w k h PT f₀ m₀ z ∧
      TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
        (step5Cand O h T ⟨0, hk0⟩ (tripleAt hk0 j)) (z.regs frontier) ∧
      y.regs frontier ≤ z.regs frontier ∧
      z.regs frontier ≤ y.regs frontier + candTime C A k T.length ∧
      z.regs idx = j ∧ z.regs k3 = k * k * k ∧ z.regs done = 0 ∧ z.regs zero = 0 ∧
      z.regs one = 1 := by
  obtain ⟨hPT, hnn, hthr, hbeta, hhalf, hkk, hk3r, hmem⟩ := hQ
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hfit ⊢
  obtain ⟨HT, hHT⟩ : ∃ v, Step5HW.time C k T.length = v := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ v, SubBW.time C k T.length (2 * (k * k)) = v := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ v, citedPolyBound C.c (k + 2 * (k * k)) = v := ⟨_, rfl⟩
  obtain ⟨AT, hAT⟩ : ∃ v, A.time k T.length (2 * (k * k)) 0 (k * k) = v := ⟨_, rfl⟩
  have hct : candTime C A k T.length = HT + ST + CP + PermOne.time k + PermOne.alloc k + AT + 60 := by
    unfold candTime; rw [hHT, hST, hCP, hAT]
  have hOT : PermOne.time k = 5 * k + 8 := rfl
  have hOA : PermOne.alloc k = k + 1 := rfl
  rw [hct] at hfit ⊢
  rw [hOT, hOA] at hfit
  have hb : ∀ q : Fin (48 + KB C A), q.val < 48 → ∀ (r : ℕ) (hr : r ≤ KB C A) (i : Fin r),
      gB hr i ≠ q := fun q hq r hr i => gB_ne hr i q hq
  have hjk : j / (k * k) ≤ j := Nat.div_le_self _ _
  have hjk' : j / k ≤ j := Nat.div_le_self _ _
  have fa : Fits w (j / (k * k)) := hk3.of_le (by omega)
  have fb : Fits w (j / (k * k) % k) := hk3.of_le (by have := Nat.mod_le (j / (k * k)) k; omega)
  have fc : Fits w (j / k) := hk3.of_le (by omega)
  have fd : Fits w (j / k % k) := hk3.of_le (by have := Nat.mod_le (j / k) k; omega)
  have fe : Fits w (j % k) := hk3.of_le (by have := Nat.mod_le j k; omega)
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  unfold cand
  refine WP.exists_execWithin ?_
  wram_exec [hidx, hkk, hnn, hF, hzero, hone]
  -- the generators of `H`
  refine WP.name fun y₁ hy₁ => ?_
  have em₁m : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by
    have e0 : a ≠ F := by omega
    have e1 : a ≠ F + 1 := by omega
    have e2 : a ≠ F + 2 := by omega
    have e3 : a ≠ F + 3 := by omega
    subst hy₁; wram_simp
  have s₁ : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ yy → q ≠ zz → q ≠ ww → q ≠ pts →
      q ≠ t → q ≠ frontier → y₁.regs q = y.regs q := by
    intro q hq e1 e2 e3 e4 e5 e6
    have := hb q hq
    subst hy₁; wram_simp
  have hβa : WordsAt y₁.mem F (([⟨0, hk0⟩, (tripleAt hk0 j).1] : List (Fin k)).map Fin.val)
      (F + 4) := by
    refine ⟨by simp, fun a ha => ?_⟩
    simp only [List.length_map, List.length_cons, List.length_nil] at ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · subst hy₁; wram_simp [hF, hzero]; rfl
    · subst hy₁; wram_simp [hF, hone]; rfl
  have hβb : WordsAt y₁.mem (F + 2)
      (([(tripleAt hk0 j).2.1, (tripleAt hk0 j).2.2] : List (Fin k)).map Fin.val) (F + 4) := by
    refine ⟨by simp, fun a ha => ?_⟩
    simp only [List.length_map, List.length_cons, List.length_nil] at ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · subst hy₁; wram_simp [hF, hone]; rfl
    · subst hy₁; wram_simp [hF, hone]; rfl
  have hfitH : Fits w (F + 4 + Step5HW.time C k T.length) := hfit.of_le (by rw [hHT]; omega)
  have a1 : y₁.regs h4 = F + 4 := by subst hy₁; wram_simp [hF, hone, gB]
  have a2 : y₁.regs h1 = k := by subst hy₁; wram_simp [hnn, gB]
  have a3 : y₁.regs h2 = radix w := by subst hy₁; wram_simp [hbeta, gB]
  have a4 : y₁.regs h3 = w / 2 := by subst hy₁; wram_simp [hhalf, gB]
  have a5 : y₁.regs h0 = PT := by subst hy₁; wram_simp [hPT, gB]
  have a6 : PermListAt w y₁.mem (y₁.regs h0) T (F + 4) := by
    rw [a5]
    exact (hT.mono_mem fun a ha => by rw [em₁m a (by omega), hmem a ha]).mono (by omega)
  have a7 : y₁.regs h6 = F := by subst hy₁; wram_simp [hF, gB]
  wram_call (Step5HW.exec C hw (y₁.comap (gB (le_KB_h C A))) (N := k) (f := F + 4) (P := F)
      (T := T) (βa := [⟨0, hk0⟩, (tripleAt hk0 j).1])
      (βb := [(tripleAt hk0 j).2.1, (tripleAt hk0 j).2.2]) rfl rfl a1 a2 a3 a4 a6 a7
      hβa hβb hfitH)
    renamed (gB_injective (le_KB_h C A)) with y₂ ⟨⟨hH₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs h5 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs h4 = v := ⟨_, rfl⟩
  have hHe := step5H_eq (O := O) T ⟨0, hk0⟩ (tripleAt hk0 j)
  have hH₂' : PermListAt w y₂.mem R₂ (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)) F₂ := by
    rw [hHe, ← hR₂, ← hF₂]; exact hH₂
  have hlo₂' : F + 4 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + 4 + HT := by rw [← hF₂, ← hHT]; exact hhi₂
  have k₂ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun i => gB_ne _ i q hq
  have hlH : (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)).length ≤ 2 * (k * k) := by
    rw [hHe, List.length_append]
    have := RemRadF.length_perms_pstabChain_le O T [⟨0, hk0⟩, (tripleAt hk0 j).1]
    have := RemRadF.length_perms_pstabChain_le O T [(tripleAt hk0 j).2.1, (tripleAt hk0 j).2.2]
    omega
  have y₂pT : y₂.regs pT = PT := by
    rw [k₂ pT (by simp), s₁ pT (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hPT]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp), s₁ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp), s₁ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hhalf]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp), s₁ one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hone]
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₁m a ha]
  have bu1 : uS (C := C) (A := A) ≠ uT := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu2 : uS (C := C) (A := A) ≠ uBeta := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu3 : uS (C := C) (A := A) ≠ uHalf := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu4 : uS (C := C) (A := A) ≠ uFr := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu5 : uT (C := C) (A := A) ≠ uBeta := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu6 : uT (C := C) (A := A) ≠ uHalf := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu7 : uT (C := C) (A := A) ≠ uFr := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu8 : uBeta (C := C) (A := A) ≠ uHalf := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu9 : uBeta (C := C) (A := A) ≠ uFr := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have bu10 : uHalf (C := C) (A := A) ≠ uFr := fun e => by
    have := congrArg Fin.val e; simp [gB] at this
  have hbu := hb pT (by simp)
  wram_exec [hR₂, hF₂, y₂pT, y₂beta, y₂half]
  -- the test `⟨T⟩ ≤ H`
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hfitS : Fits w (F₂ + citedPolyBound C.c (k + (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)).length)) :=
    hfit.of_le (by
      have := membership_citedPolyBound_le C.c (show k + (step5H O T ⟨0, hk0⟩
        (tripleAt hk0 j)).length ≤ k + 2 * (k * k) by omega)
      omega)
  obtain ⟨y₄, hy₄, hfl₄, hmem₄, -, -, -, -, hfr₄, hframe₄⟩ :=
    SubBW.exec_rename C (gB (le_KB_u C A)) (gB_injective _) hw y₃ (N := k) (f := F₂)
      (S := T) (T := step5H O T ⟨0, hk0⟩ (tripleAt hk0 j))
      (by show y₃.regs uFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs uBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs uHalf = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs uS) T F₂
          rw [em₃, show y₃.regs uS = PT by subst hy₃; wram_simp]
          exact ((hT.mono_mem fun a ha => by rw [m₂ a (by omega), hmem a ha]).mono (by omega)))
      (by show PermListAt w y₃.mem (y₃.regs uT) _ F₂
          rw [em₃, show y₃.regs uT = R₂ by subst hy₃; wram_simp]
          exact hH₂')
      hfitS
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun i => gB_ne _ i q hq
  have s₃ : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ pH → q ≠ frontier →
      y₃.regs q = y₂.regs q := by
    intro q hq e1 e2
    have := hb q hq
    subst hy₃; wram_simp
  have y₄fr : y₄.regs frontier = F₂ := by
    rw [k₄ frontier (by simp)]; subst hy₃; wram_simp
  have y₄pH : y₄.regs pH = R₂ := by
    rw [k₄ pH (by simp)]; subst hy₃; wram_simp
  have m₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  -- the frame of the own registers kept by the triple
  have keep₄ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 15)) →
      y₄.regs q = y.regs q := by
    intro q hq
    have hq48 : q.val < 48 := by omega
    rw [k₄ q hq48, s₃ q hq48 (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), k₂ q hq48,
      s₁ q hq48 (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
  have y₄one : y₄.regs one = 1 := (keep₄ one (by simp)).trans hone
  have y₄zero : y₄.regs zero = 0 := (keep₄ zero (by simp)).trans hzero
  have y₄PT : y₄.regs pT = PT := (keep₄ pT (by simp)).trans hPT
  have y₄nn : y₄.regs nn = k := (keep₄ nn (by simp)).trans hnn
  have y₄thr : y₄.regs thr = h := (keep₄ thr (by simp)).trans hthr
  have y₄beta : y₄.regs beta = radix w := (keep₄ beta (by simp)).trans hbeta
  have y₄half : y₄.regs half = w / 2 := (keep₄ half (by simp)).trans hhalf
  have y₄kk : y₄.regs kk = k * k := (keep₄ kk (by simp)).trans hkk
  have y₄k3 : y₄.regs k3 = k * k * k := (keep₄ k3 (by simp)).trans hk3r
  have y₄idx : y₄.regs idx = j := (keep₄ idx (by simp)).trans hidx
  have y₄done : y₄.regs done = 0 := (keep₄ done (by simp)).trans hdone
  have hST' : SubBW.time C k T.length (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)).length ≤ ST := by
    rw [← hST]; exact SubBW.time_mono C (le_refl k) (le_refl _) hlH
  have hmemF : ∀ a < f₀, y₄.mem a = m₀ a := fun a ha => by
    rw [m₄ a (by omega), m₂ a (by omega), hmem a ha]
  cases hsb : subB O T (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)) with
  | true =>
    have hfl₄' : y₄.regs uFlag = 1 := by rw [hfl₄, hsb]; rfl
    wram_exec [hfl₄', y₄one, y₄zero]
    refine ⟨⟨by wram_simp [y₄PT], by wram_simp [y₄nn], by wram_simp [y₄thr],
      by wram_simp [y₄beta], by wram_simp [y₄half], by wram_simp [y₄kk], by wram_simp [y₄k3],
      fun a ha => by wram_simp; exact hmemF a ha⟩, ?_, by wram_simp [y₄fr]; omega,
      by wram_simp [y₄fr]; omega, by wram_simp [y₄idx], by wram_simp [y₄k3],
      by wram_simp [y₄done], by wram_simp [y₄zero], by wram_simp [y₄one]⟩
    rw [step5Cand_of_sub hsb]
    show _ = 0
    wram_simp
  | false =>
    have hfl₄' : y₄.regs uFlag = 0 := by rw [hfl₄, hsb]; rfl
    have hfitO : Fits w (F₂ + PermOne.alloc k) := hfit.of_le (by rw [hOA]; omega)
    wram_exec [hfl₄', y₄one, y₄zero, y₄fr, y₄nn]
    refine WP.name fun y₅ hy₅ => ?_
    have a8 : y₅.regs oFr = F₂ := by subst hy₅; wram_simp [y₄fr, gB]
    have a9 : y₅.regs oN = k := by subst hy₅; wram_simp [y₄nn, gB]
    obtain ⟨y₆, hy₆, hres₆, hI₆, hfr₆, hmem₆, -, hframe₆⟩ :=
      PermOne.exec_rename (gB (le_KB_o C A)) (gB_injective _) y₅ (N := k) (f := F₂) a8 a9 hfitO
    refine WP.of_execWithin hy₆ ?_
    have k₆ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₆.regs q = y₅.regs q :=
      fun q hq => hframe₆ q fun i => gB_ne _ i q hq
    have s₅ : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ fl → y₅.regs q = y₄.regs q := by
      intro q hq e1
      have := hb q hq
      subst hy₅; wram_simp
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs oFr = v := ⟨_, rfl⟩
    have hres₆' : y₆.regs oRes = F₂ := hres₆
    have hI₆' : PermAt w y₆.mem F₂ (1 : Equiv.Perm (Fin k)) F₆ := by rw [← hF₆]; exact hI₆
    have hfr₆' : F₆ ≤ F₂ + (k + 1) := by rw [← hF₆, ← hOA]; exact hfr₆
    have hF₂F₆ : F₂ ≤ F₆ := by have := hI₆'.1; omega
    wram_exec [hres₆', hF₆]
    refine WP.name fun y₇ hy₇ => ?_
    have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
    have keep₇ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
        y₇.regs q = y₄.regs q := by
      intro q hq
      have e1 : q ≠ pI := Fin.ne_of_val_ne (by simp; omega)
      have e2 : q ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      have e3 : q ≠ fl := Fin.ne_of_val_ne (by simp; omega)
      have hq48 : q.val < 48 := by omega
      rw [show y₇.regs q = y₆.regs q by subst hy₇; wram_simp, k₆ q hq48, s₅ q hq48 e3]
    have y₇pI : y₇.regs pI = F₂ := by subst hy₇; wram_simp [hres₆']
    have y₇fr : y₇.regs frontier = F₆ := by subst hy₇; wram_simp [hF₆]
    have hsrc : ∀ i : Fin A.r, gB (le_KB_a C A) i ≠ (pT : Fin (48 + KB C A)) ∧
        gB (le_KB_a C A) i ≠ pH ∧ gB (le_KB_a C A) i ≠ pI ∧ gB (le_KB_a C A) i ≠ nn ∧
        gB (le_KB_a C A) i ≠ thr ∧ gB (le_KB_a C A) i ≠ kk ∧ gB (le_KB_a C A) i ≠ beta ∧
        gB (le_KB_a C A) i ≠ half ∧ gB (le_KB_a C A) i ≠ frontier :=
      fun i => ⟨gB_ne _ i _ (by simp), gB_ne _ i _ (by simp), gB_ne _ i _ (by simp),
        gB_ne _ i _ (by simp), gB_ne _ i _ (by simp), gB_ne _ i _ (by simp),
        gB_ne _ i _ (by simp), gB_ne _ i _ (by simp), gB_ne _ i _ (by simp)⟩
    have hmem₇ : ∀ a < F₂, y₇.mem a = y₄.mem a := fun a ha => by
      rw [em₇, hmem₆ a ha, em₅]
    have hAt : A.time k T.length (permListRep.size (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)))
        (permRep.size (1 : Equiv.Perm (Fin k))) (k * k) =
        A.time k T.length (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)).length 0 (k * k) := rfl
    have hAT' : A.time k T.length (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)).length 0 (k * k) ≤
        AT := by
      rw [← hAT]; exact A.time_mono (le_refl _) (le_refl _) hlH (le_refl 0) (le_refl _)
    obtain ⟨y₈, hy₈, hto, -, hlo₈, hhi₈, hmem₈, hframe₈⟩ :=
      TestCallW.exec A (gB_injective (le_KB_a C A)) hsrc hw y₇ (N := k) (f := F₆) (h := h)
        (u := k * k) (S := T) (c := step5H O T ⟨0, hk0⟩ (tripleAt hk0 j))
        (x₀ := (1 : Equiv.Perm (Fin k)))
        ((keep₇ beta (by simp)).trans y₄beta) ((keep₇ half (by simp)).trans y₄half) y₇fr
        ((keep₇ nn (by simp)).trans y₄nn) ((keep₇ thr (by simp)).trans y₄thr)
        ((keep₇ kk (by simp)).trans y₄kk)
        (by
          rw [(keep₇ pT (by simp)).trans y₄PT]
          exact (hT.mono_mem fun a ha => by
            rw [hmem₇ a (by omega), m₄ a (by omega), m₂ a (by omega), hmem a ha]).mono
            (by omega))
        (by
          show PermListAt w y₇.mem (y₇.regs pH) _ F₆
          rw [(keep₇ pH (by simp)).trans y₄pH]
          exact (hH₂'.mono_mem fun a ha => by rw [hmem₇ a ha, m₄ a ha]).mono hF₂F₆)
        (by show PermAt w y₇.mem (y₇.regs pI) 1 F₆; rw [y₇pI, em₇]; exact hI₆')
        (hfit.of_le (by rw [hAt]; omega))
    refine WP.of_execWithin hy₈ ?_
    rw [hAt] at hhi₈
    have hlo₈' : F₆ ≤ y₈.regs (aFr (C := C) (A := A)) := hlo₈
    have hhi₈' : y₈.regs (aFr (C := C) (A := A)) ≤
        F₆ + A.time k T.length (step5H O T ⟨0, hk0⟩ (tripleAt hk0 j)).length 0 (k * k) := hhi₈
    have k₈ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₈.regs q = y₇.regs q :=
      fun q hq => hframe₈ q fun i => gB_ne _ i q hq
    have hbt := hb tag (by simp)
    have hbd := hb deg (by simp)
    have hbr := hb res (by simp)
    have hbf := hb frontier (by simp)
    have y₈PT : y₈.regs pT = PT := by rw [k₈ pT (by simp), keep₇ pT (by simp), y₄PT]
    have y₈nn : y₈.regs nn = k := by rw [k₈ nn (by simp), keep₇ nn (by simp), y₄nn]
    have y₈thr : y₈.regs thr = h := by rw [k₈ thr (by simp), keep₇ thr (by simp), y₄thr]
    have y₈beta : y₈.regs beta = radix w := by
      rw [k₈ beta (by simp), keep₇ beta (by simp), y₄beta]
    have y₈half : y₈.regs half = w / 2 := by
      rw [k₈ half (by simp), keep₇ half (by simp), y₄half]
    have y₈kk : y₈.regs kk = k * k := by rw [k₈ kk (by simp), keep₇ kk (by simp), y₄kk]
    have y₈k3 : y₈.regs k3 = k * k * k := by rw [k₈ k3 (by simp), keep₇ k3 (by simp), y₄k3]
    have y₈idx : y₈.regs idx = j := by rw [k₈ idx (by simp), keep₇ idx (by simp), y₄idx]
    have y₈done : y₈.regs done = 0 := by rw [k₈ done (by simp), keep₇ done (by simp), y₄done]
    have y₈zero : y₈.regs zero = 0 := by rw [k₈ zero (by simp), keep₇ zero (by simp), y₄zero]
    have y₈one : y₈.regs one = 1 := by rw [k₈ one (by simp), keep₇ one (by simp), y₄one]
    have hmem₈F : ∀ a < f₀, y₈.mem a = m₀ a := fun a ha => by
      rw [hmem₈ a (by omega), hmem₇ a (by omega), hmemF a ha]
    wram_exec []
    refine ⟨⟨by wram_simp [y₈PT], by wram_simp [y₈nn], by wram_simp [y₈thr],
      by wram_simp [y₈beta], by wram_simp [y₈half], by wram_simp [y₈kk], by wram_simp [y₈k3],
      fun a ha => by wram_simp; exact hmem₈F a ha⟩, ?_, by wram_simp; omega,
      by wram_simp; omega, by wram_simp [y₈idx], by wram_simp [y₈k3],
      by wram_simp [y₈done], by wram_simp [y₈zero], by wram_simp [y₈one]⟩
    rw [step5Cand_of_not_sub hsb]
    wram_simp
    exact hto

end Cand

/-! ### Step 5 -/

section Main

variable (C : MembershipCode O) (A : CosetTestCode O)

set_option maxHeartbeats 16000000 in
/-- **Step 5 on the word RAM.** With generators `T` (`PermListAt`, degree `k` in `nn`) at `pT`
below the frontier `f`, the threshold `h` in `thr`, `radix w` and `w / 2` in `beta`, `half`, the
program computes `step5F O h T` (`TestOutAt`) within `time C A k |T|` instructions, in the shape
of `StepCodeW.exec`. -/
theorem exec {w : ℕ} (x : Data (48 + KB C A)) {k f h : ℕ} {T : List (Equiv.Perm (Fin k))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = k) (hthr : x.regs thr = h)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hfit : Fits w (f + time C A k T.length)) :
    CitedRun w (code C A) x frontier [pT, nn, thr, beta, half] f (time C A k T.length) fun y =>
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (step5F O h T)
        (y.regs frontier) := by
  obtain ⟨PT, hPT⟩ : ∃ v, x.regs pT = v := ⟨_, rfl⟩
  rw [hPT] at hT
  have htime : time C A k T.length =
      k * k * k * (candTime C A k T.length + 8) + k * k * k + 40 := rfl
  rw [htime] at hfit ⊢
  have hdist : k * k * k * (candTime C A k T.length + 8) =
      k * k * k * candTime C A k T.length + 8 * (k * k * k) := by ring
  have f2 : Fits w 2 := hfit.of_le (by omega)
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  by_cases hk : 2 ≤ k
  · have hk' : ¬k < 2 := by omega
    have hk0 : 0 < k := by omega
    have hk2 : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hk0
    have fkk : Fits w (k * k) := hfit.of_le (by omega)
    have fk3 : Fits w (k * k * k) := hfit.of_le (by omega)
    wram_exec [hnn, hk']
    refine WP.name fun y₃ hy₃ => ?_
    have hQ₃ : Q5 w k h PT f x.mem y₃ := by
      subst hy₃
      exact ⟨by wram_simp [hPT], by wram_simp [hnn], by wram_simp [hthr], by wram_simp [hbeta],
        by wram_simp [hhalf], by wram_simp [hnn], by wram_simp [hnn], fun a ha => by wram_simp⟩
    have hcand : ∀ (j : ℕ) (hj : j < (triples k).length) (y : Data (48 + KB C A)),
        Q5 w k h PT f x.mem y → True → y.regs idx = j → y.regs k3 = (triples k).length →
        y.regs done = 0 → y.regs zero = 0 → y.regs one = 1 → f ≤ y.regs frontier →
        y.regs frontier ≤ f + j * candTime C A k T.length →
        ∃ z, ExecWithin w (cand C A) y z (candTime C A k T.length) ∧ Q5 w k h PT f x.mem z ∧
          TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
            (step5Cand O h T ⟨0, hk0⟩ (triples k)[j]) (z.regs frontier) ∧
          (step5Cand O h T ⟨0, hk0⟩ (triples k)[j] = .pass → True) ∧
          y.regs frontier ≤ z.regs frontier ∧
          z.regs frontier ≤ y.regs frontier + candTime C A k T.length ∧
          z.regs idx = j ∧ z.regs k3 = (triples k).length ∧ z.regs done = 0 ∧
          z.regs zero = 0 ∧ z.regs one = 1 := by
      intro j hj y hQ _ hidx hlim hdone hzero hone hlo hhi
      have hj' : j < k * k * k := by rw [← length_triples k]; exact hj
      have hjT : (j + 1) * candTime C A k T.length ≤ k * k * k * candTime C A k T.length :=
        Nat.mul_le_mul_right _ hj'
      rw [Nat.succ_mul] at hjT
      obtain ⟨z, hz, hQz, houtz, hloz, hhiz, hidxz, hk3z, hdonez, hzeroz, honez⟩ :=
        cand_exec C A hw hT hk0 hj' fk3 y hQ hidx hzero hone hdone hlo (hfit.of_le (by omega))
      rw [getElem_triples hk0 hj, length_triples]
      exact ⟨z, hz, hQz, houtz, fun _ => trivial, hloz, hhiz, hidxz, hk3z, hdonez, hzeroz, honez⟩
    obtain ⟨y₄, hy₄, hQ₄, hout₄, hlo₄, hhi₄⟩ :=
      FoLoopW.exec (cand := cand C A) (idx := idx) (lim := k3) (done := done) (tag := tag)
        (deg := deg) (res := res) (frontier := frontier) (zero := zero) (one := one) (w := w)
        (fo := step5Cand O h T ⟨0, hk0⟩) (l := triples k) (Q := Q5 w k h PT f x.mem)
        (Rd := fun _ => True) (Tc := candTime C A k T.length) (F₀ := f)
        (by simp [Fin.ext_iff]) q5_frame (fun _ _ _ _ _ => trivial)
        (by rw [length_triples]; exact fk3) hcand y₃ hQ₃ trivial
        (by subst hy₃; wram_simp) (by rw [length_triples]; subst hy₃; wram_simp [hnn])
        (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
        (by subst hy₃; wram_simp) (by subst hy₃; wram_simp [hf])
    rw [length_triples] at hy₄ hhi₄
    refine WP.of_execWithin hy₄ ?_
    obtain ⟨q1, q2, q3, q4, q5, -, -, q8⟩ := hQ₄
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => q8 a ha, fun q hq => ?_⟩
    · rw [step5F_of_two_le hk]; exact hout₄
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [q1, hPT]
      · rw [q2, hnn]
      · rw [q3, hthr]
      · rw [q4, hbeta]
      · rw [q5, hhalf]
  · have hk' : k < 2 := by omega
    wram_exec [hnn, hk']
    refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a ha => by wram_simp,
      fun q hq => ?_⟩
    · rw [step5F_of_lt hk]
      wram_simp
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-- **Step 5 as a step code.** -/
def stepCode : StepCodeW O (@step5F O) where
  r := 48 + KB C A
  code := code C A
  pT := pT
  nn := nn
  thr := thr
  beta := beta
  half := half
  frontier := frontier
  tag := tag
  deg := deg
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  time := time C A
  time_mono := time_mono C A
  exec {_} x {_ _ _} {_} hw hbeta hhalf hf hnn hthr hT hfit :=
    exec C A x hw hbeta hhalf hf hnn hthr hT hfit

theorem stepCode_code : (stepCode C A).code = code C A := rfl

end Main

end PnsStep5W

end ShortestVectorLIP.WordRAM.KL90W
