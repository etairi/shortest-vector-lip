import ShortestVectorLIP.WordRAM.KL90.ConjSubsW1
import ShortestVectorLIP.WordRAM.Groups.CanonTransporter2

/-!
# [KL90] stage W5 on the word RAM: one round of the conjugate enumeration

Word-RAM (Level W) refinement of one round of `cLoop` (`ConjSubsW1.lean`, the enumeration of the
conjugates of a subgroup of the socle-factor procedure, `Algorithm/KL90/SocleConj.lean`): the first
image `conjL S[q % |S|] L[q / |S|]`, `q < |L| |S|`, whose generated subgroup is not that of an entry
of `L` (`cNew O S L`). No result of the paper is proved here.

## The program `ScanW C` (`32 + (16 + (C.r + 16))` registers: `pS 0, pA 1, beta 2, half 3,
frontier 4, fd 5, ny 6, …`; one bank at `32` shared by `PermInv`, `ConjGensW`, `AnyEqW`)

`|L| |S|` iterations with a found flag `fd`; while nothing is found, the candidate `q`:
`s = S[q % |S|]`, `s⁻¹` (`PermInv`), `s L[q / |S|] s⁻¹` (`ConjGensW`), the test `AnyEqW`; a new
candidate sets `fd` and its pointer `ny`. **`cNew O S L`** as `fd` and `ny` (`exec`); every candidate
is kept in memory (the frontier only grows).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- A list of lists below `f` is below every larger frontier. -/
theorem permListListAt_of_le {w : ℕ} {m : ℕ → ℕ} {p N f f' : ℕ}
    {L : List (List (Equiv.Perm (Fin N)))} (h : PermListListAt w m p L f) (hf : f ≤ f') :
    PermListListAt w m p L f' :=
  ⟨by have := h.1; omega, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

namespace ScanW

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ := 16 + (C.r + 16)

variable (C : MembershipCode O)

/-- The bank of `PermInv`. -/
def ib (j : Fin 12) : Fin (32 + KB C) := ⟨32 + j.val, by have := j.2; simp only [KB]; omega⟩
/-- The bank of `ConjGensW`. -/
def cb (j : Fin 24) : Fin (32 + KB C) := ⟨32 + j.val, by have := j.2; simp only [KB]; omega⟩
/-- The bank of `AnyEqW`. -/
def ab (j : Fin (16 + (C.r + 16))) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; simp only [KB]; omega⟩

theorem ib_injective : (ib C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ib] at this; exact Fin.ext (by omega)
theorem cb_injective : (cb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [cb] at this; exact Fin.ext (by omega)
theorem ab_injective : (ab C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)
theorem ib_ne (j : Fin 12) (i : Fin (32 + KB C)) (hi : i.val < 32) : ib C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ib] at this; omega
theorem cb_ne (j : Fin 24) (i : Fin (32 + KB C)) (hi : i.val < 32) : cb C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [cb] at this; omega
theorem ab_ne (j : Fin (16 + (C.r + 16))) (i : Fin (32 + KB C)) (hi : i.val < 32) : ab C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ab] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the list of lists `L` (kept). -/
abbrev pA : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: `1` iff a new image was found. -/
abbrev fd : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the address of the new image. -/
abbrev ny : Fin (32 + M) := ⟨6, by omega⟩
/-- Loop index. -/
abbrev q : Fin (32 + M) := ⟨7, by omega⟩
/-- The number `|L| |S|` of candidates. -/
abbrev lim : Fin (32 + M) := ⟨8, by omega⟩
/-- `|S|`. -/
abbrev ns : Fin (32 + M) := ⟨9, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨11, by omega⟩
/-- The entry index `q / |S|`. -/
abbrev ii : Fin (32 + M) := ⟨12, by omega⟩
/-- The generator index `q % |S|`. -/
abbrev jj : Fin (32 + M) := ⟨13, by omega⟩
/-- The address of the generator. -/
abbrev ps : Fin (32 + M) := ⟨14, by omega⟩
/-- The address of the entry. -/
abbrev pe : Fin (32 + M) := ⟨15, by omega⟩
/-- The address of the inverse of the generator. -/
abbrev pinv : Fin (32 + M) := ⟨16, by omega⟩
/-- The address of the candidate. -/
abbrev py : Fin (32 + M) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨18, by omega⟩
/-- `|L|`. -/
abbrev ln : Fin (32 + M) := ⟨19, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `PermInv.pa`. -/
abbrev iPa : Fin (32 + KB C) := ib C PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr : Fin (32 + KB C) := ib C PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes : Fin (32 + KB C) := ib C PermInv.res
/-- Bank register `ConjGensW.ph`. -/
abbrev cPh : Fin (32 + KB C) := cb C ConjGensW.ph
/-- Bank register `ConjGensW.phi`. -/
abbrev cPhi : Fin (32 + KB C) := cb C ConjGensW.phi
/-- Bank register `ConjGensW.px`. -/
abbrev cPx : Fin (32 + KB C) := cb C ConjGensW.px
/-- Bank register `ConjGensW.frontier`. -/
abbrev cFr : Fin (32 + KB C) := cb C ConjGensW.frontier
/-- Bank register `ConjGensW.res`. -/
abbrev cRes : Fin (32 + KB C) := cb C ConjGensW.res
/-- Bank register `AnyEqW.py`. -/
abbrev aPy : Fin (32 + KB C) := ab C AnyEqW.py
/-- Bank register `AnyEqW.pA`. -/
abbrev aPA : Fin (32 + KB C) := ab C AnyEqW.pA
/-- Bank register `AnyEqW.beta`. -/
abbrev aBeta : Fin (32 + KB C) := ab C AnyEqW.beta
/-- Bank register `AnyEqW.half`. -/
abbrev aHalf : Fin (32 + KB C) := ab C AnyEqW.half
/-- Bank register `AnyEqW.frontier`. -/
abbrev aFr : Fin (32 + KB C) := ab C AnyEqW.frontier
/-- Bank register `AnyEqW.flag`. -/
abbrev aFlag : Fin (32 + KB C) := ab C AnyEqW.flag

end BRegs

/-- **One candidate** (skipped once a new image is found). -/
def body : Code .standard (32 + KB C) := ram[
  if fd = zero then [
    ii ← q / ns; jj ← q % ns;
    ps ← pS + one; ps ← ps + jj; ps ← *ps;
    pe ← pA + one; pe ← pe + ii; pe ← *pe;
    iPa ← ps; iFr ← frontier; ⟪PermInv.program.rename (ib C)⟫; pinv ← iRes; frontier ← iFr;
    cPh ← ps; cPhi ← pinv; cPx ← pe; cFr ← frontier;
    ⟪ConjGensW.program.rename (cb C)⟫; py ← cRes; frontier ← cFr;
    aPy ← py; aPA ← pA; aBeta ← beta; aHalf ← half; aFr ← frontier;
    ⟪(AnyEqW.program C).rename (ab C)⟫; t ← aFlag;
    if t = zero then [ fd ← one; ny ← py ] else [ t ← t ] ]
  else [ t ← t ];
  q ← q + one ]

/-- All candidates. -/
def loop : Code .standard (32 + KB C) := .loop (.lt q lim) (body C)

/-- **One round of the enumeration**: `cNew O S L` as the flag `fd` and the pointer `ny`. -/
def program : Code .standard (32 + KB C) := ram[
  one ← #1; zero ← #0; fd ← #0; ny ← #0; q ← #0; ln ← *pA; ns ← *pS; lim ← ln * ns;
  ⟪loop C⟫ ]

/-- The instruction and cell bound of one candidate, for degree `n`, `l` entries and lists of at
most `a` generators. -/
def candT (n l a : ℕ) : ℕ :=
  PermInv.time n + PermInv.alloc n + ConjGensW.time n a + ConjGensW.alloc n a +
    AnyEqW.time C n l a + 60

/-- **The instruction bound** for degree `n`, `l` entries, `s` generators and lists of at most `a`
generators (with the oracle's scratch). -/
def time (n l s a : ℕ) : ℕ := l * s * (candT C n l a + 2) + citedPolyBound C.c (n + a) + 20

theorem candT_mono {n n' l l' a a' : ℕ} (hn : n ≤ n') (hl : l ≤ l') (ha : a ≤ a') :
    candT C n l a ≤ candT C n' l' a' := by
  unfold candT PermInv.time PermInv.alloc ConjGensW.time ConjGensW.alloc
  have h1 := AnyEqW.time_mono C hn hl ha
  have h2 : a * (18 * n + 40) ≤ a' * (18 * n' + 40) := Nat.mul_le_mul ha (by omega)
  have h3 : a * (2 * (n + 1)) ≤ a' * (2 * (n' + 1)) := Nat.mul_le_mul ha (by omega)
  omega

theorem time_mono {n n' l l' s s' a a' : ℕ} (hn : n ≤ n') (hl : l ≤ l') (hs : s ≤ s')
    (ha : a ≤ a') : time C n l s a ≤ time C n' l' s' a' := by
  unfold time
  have h1 := candT_mono C hn hl ha
  have h2 : l * s ≤ l' * s' := Nat.mul_le_mul hl hs
  have h3 := Nat.mul_le_mul h2 (Nat.add_le_add_right h1 2)
  have h4 := membership_citedPolyBound_le C.c (show n + a ≤ n' + a' by omega)
  omega

/-- The scan after `k` candidates. -/
abbrev scanAt {n : ℕ} (S : List (Equiv.Perm (Fin n))) (L : List (List (Equiv.Perm (Fin n))))
    (k : ℕ) : Option (List (Equiv.Perm (Fin n))) :=
  ((cImgs S L).take k).find? (cNewP O L)

/-- The loop invariant after `k` candidates. -/
structure Inv (w : ℕ) (x : Data (32 + KB C)) {n : ℕ} (S : List (Equiv.Perm (Fin n)))
    (L : List (List (Equiv.Perm (Fin n)))) (f B : ℕ) (k : ℕ) (y : Data (32 + KB C)) : Prop where
  keep : ∀ r : Fin (32 + KB C), r.val < 4 → y.regs r = x.regs r
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  ns_eq : y.regs ns = S.length
  lim_eq : y.regs lim = L.length * S.length
  fd_eq : y.regs fd = if (scanAt (O := O) S L k).isSome then 1 else 0
  ny_eq : ∀ Y, scanAt (O := O) S L k = some Y → PermListAt w y.mem (y.regs ny) Y (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + k * B
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 16000000 in
/-- **One candidate.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f a : ℕ}
    {S : List (Equiv.Perm (Fin n))} {L : List (List (Equiv.Perm (Fin n)))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hL : PermListListAt w x.mem (x.regs pA) L f)
    (hLa : ∀ e ∈ L, e.length ≤ a)
    (hfit : Fits w (f + time C n L.length S.length a)) (y : Data (32 + KB C))
    (hy : Inv C w x S L f (candT C n L.length a) (y.regs q) y)
    (hlt : y.regs q < L.length * S.length) :
    ∃ z, ExecWithin w (body C) y z (candT C n L.length a) ∧
      Inv C w x S L f (candT C n L.length a) (y.regs q + 1) z ∧ z.regs q = y.regs q + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs q = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, h1, h0, hns, hlim, hfd, hny, hflo, hfhi, hmlo⟩ := hy
  have yS : y.regs pS = x.regs pS := hkeep pS (by simp)
  have yA : y.regs pA = x.regs pA := hkeep pA (by simp)
  have ybeta : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hny hflo hfhi
  set B := candT C n L.length a with hB
  have htime : time C n L.length S.length a =
      L.length * S.length * (B + 2) + citedPolyBound C.c (n + a) + 20 := rfl
  have hkB : (k + 1) * B ≤ L.length * S.length * B := Nat.mul_le_mul_right _ hlt
  have hkB2 : L.length * S.length * B ≤ L.length * S.length * (B + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hexp : (k + 1) * B = k * B + B := by ring
  have hB60 : 60 ≤ B := by rw [hB]; unfold candT; omega
  have hlen := length_cImgs S L
  have hk1 : Fits w (k + 1) := by
    refine hfit.of_le ?_
    have : L.length * S.length ≤ L.length * S.length * (B + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hs : (scanAt (O := O) S L k).isSome = true
  · -- already found: skip
    rw [ite_eq_left hs] at hfd
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 hs
    have hnext : scanAt (O := O) S L (k + 1) = scanAt (O := O) S L k := by
      unfold scanAt
      rw [scan_find?_take_succ _ _ k (by omega)]
      unfold scanAt at hY
      rw [hY]
    unfold body
    wram_exec [hfd, h0, hk, h1]
    refine ⟨⟨fun r hr => ?_, by wram_simp [h1], by wram_simp [h0], by wram_simp [hns],
      by wram_simp [hlim], ?_, fun Y' hY' => ?_, by wram_simp [hF]; omega,
      by wram_simp [hF]; omega, fun a ha => by wram_simp; exact hmlo a ha⟩, by wram_simp⟩
    · have n1 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
      have n2 : r ≠ q := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
      wram_simp
      exact hkeep r hr
    · rw [hnext]; wram_simp [hfd]; rw [ite_eq_left hs]
    · rw [hnext] at hY'
      wram_simp [hF]
      exact hny Y' hY'
  · -- not found yet: the candidate `k`
    have hsn : scanAt (O := O) S L k = none := by
      cases h : scanAt (O := O) S L k with
      | none => rfl
      | some _ => rw [h] at hs; exact absurd rfl hs
    rw [ite_eq_right hs] at hfd
    have hq : k < (cImgs S L).length := by omega
    obtain ⟨hi, hj, hcand⟩ := getElem_cImgs S L k hq
    set e := L[k / S.length] with he
    set s := S[k % S.length] with hsd
    have hSpos : 0 < S.length := by
      rcases Nat.eq_zero_or_pos S.length with h | h
      · rw [h, Nat.mul_zero] at hlt; omega
      · exact h
    have hea : e.length ≤ a := hLa e (List.getElem_mem hi)
    have hSy : PermListAt w y.mem (x.regs pS) S F := (hS.mono_mem hmlo).mono hflo
    have hLy : PermListListAt w y.mem (x.regs pA) L F := permListListAt_of_le (hL.mono_mem hmlo) hflo
    have hsP : PermAt w y.mem (y.mem (x.regs pS + 1 + k % S.length)) s F := hSy.2.2 _ hj
    have heP : PermListAt w y.mem (y.mem (x.regs pA + 1 + k / S.length)) e F := hLy.2.2 _ hi
    have hpS1 : x.regs pS + 1 + k % S.length < F := by have := hSy.1; omega
    have hpA1 : x.regs pA + 1 + k / S.length < F := by have := hLy.1; omega
    have fS : Fits w (x.regs pS + 1 + k % S.length) := hfit.of_le (by omega)
    have fA : Fits w (x.regs pA + 1 + k / S.length) := hfit.of_le (by omega)
    have fA1 : Fits w (x.regs pA + 1) := fA.of_le (Nat.le_add_right _ _)
    have fS1 : Fits w (x.regs pS + 1) := fS.of_le (Nat.le_add_right _ _)
    have hBd : B = PermInv.time n + PermInv.alloc n + ConjGensW.time n a +
        ConjGensW.alloc n a + AnyEqW.time C n L.length a + 60 := rfl
    have hCT : ConjGensW.time n e.length ≤ ConjGensW.time n a := by
      unfold ConjGensW.time; have := Nat.mul_le_mul_right (18 * n + 40) hea; omega
    have hCA : ConjGensW.alloc n e.length ≤ ConjGensW.alloc n a := by
      unfold ConjGensW.alloc; have := Nat.mul_le_mul_right (2 * (n + 1)) hea; omega
    have b1 : iPa (C := C) ≠ iFr := fun e => by have := congrArg Fin.val e; simp [ib] at this
    have b2 : cPh (C := C) ≠ cPhi := fun e => by have := congrArg Fin.val e; simp [cb] at this
    have b3 : cPh (C := C) ≠ cPx := fun e => by have := congrArg Fin.val e; simp [cb] at this
    have b4 : cPh (C := C) ≠ cFr := fun e => by have := congrArg Fin.val e; simp [cb] at this
    have b5 : cPhi (C := C) ≠ cPx := fun e => by have := congrArg Fin.val e; simp [cb] at this
    have b6 : cPhi (C := C) ≠ cFr := fun e => by have := congrArg Fin.val e; simp [cb] at this
    have b7 : cPx (C := C) ≠ cFr := fun e => by have := congrArg Fin.val e; simp [cb] at this
    have a1 : aPy (C := C) ≠ aPA := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a2 : aPy (C := C) ≠ aBeta := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a3 : aPy (C := C) ≠ aHalf := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a4 : aPy (C := C) ≠ aFr := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a5 : aPA (C := C) ≠ aBeta := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a6 : aPA (C := C) ≠ aHalf := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a7 : aPA (C := C) ≠ aFr := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a8 : aBeta (C := C) ≠ aHalf := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a9 : aBeta (C := C) ≠ aFr := fun e => by have := congrArg Fin.val e; simp [ab] at this
    have a10 : aHalf (C := C) ≠ aFr := fun e => by have := congrArg Fin.val e; simp [ab] at this
    unfold body
    wram_exec [hfd, h0, hk, hns, yS, yA, h1]
    -- the inverse of the generator
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have r₁ : ∀ r : Fin (32 + KB C), r.val < 32 → r ≠ ii → r ≠ jj → r ≠ ps → r ≠ pe →
        y₁.regs r = y.regs r := by
      intro r hr d1 d2 d3 d4
      have e1 : ∀ j, ib C j ≠ r := fun j => ib_ne C j r hr
      subst hy₁; wram_simp
    have hps₁ : y₁.regs ps = y.mem (x.regs pS + 1 + k % S.length) := by
      subst hy₁; wram_simp
    have hpe₁ : y₁.regs pe = y.mem (x.regs pA + 1 + k / S.length) := by
      subst hy₁; wram_simp
    wram_call (PermInv.exec_rename (ib C) (ib_injective C) y₁ (σ := s) (f := F)
        (by show y₁.regs iFr = F; subst hy₁; wram_simp [hF])
        (by show PermAt w y₁.mem (y₁.regs iPa) s F; rw [em₁]; subst hy₁; wram_simp; exact hsP)
        (hfit.of_le (by omega)))
      with y₂ ⟨hres₂, hinv₂, hfr₂, hmem₂, -, hout₂⟩
    have k₂ : ∀ r : Fin (32 + KB C), r.val < 32 → y₂.regs r = y₁.regs r :=
      fun r hr => hout₂ r fun j => ib_ne C j r hr
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs iFr = v := ⟨_, rfl⟩
    have hinv₂' : PermAt w y₂.mem F s⁻¹ F₁ := by rw [← hF₁]; exact hinv₂
    have hF₁hi : F₁ ≤ F + PermInv.alloc n := by rw [← hF₁]; exact hfr₂
    have hF₁lo : F < F₁ := by have := hinv₂'.1; omega
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    wram_exec [hres₂, hF₁, k₂ ps (by simp), hps₁, k₂ pe (by simp), hpe₁]
    -- the conjugated list
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (ConjGensW.exec_rename (cb C) (cb_injective C) y₃ (X := e) (h := s) (f := F₁)
        (by show y₃.regs cFr = F₁; subst hy₃; wram_simp)
        (by show PermAt w y₃.mem (y₃.regs cPh) s F₁; rw [em₃]; subst hy₃; wram_simp
            exact (hsP.mono_mem m₂).mono (by omega))
        (by show PermAt w y₃.mem (y₃.regs cPhi) s⁻¹ F₁; rw [em₃]; subst hy₃; wram_simp
            exact hinv₂')
        (by show PermListAt w y₃.mem (y₃.regs cPx) e F₁; rw [em₃]; subst hy₃; wram_simp
            exact (heP.mono_mem m₂).mono (by omega))
        (hfit.of_le (by omega)))
      with y₄ ⟨hres₄, hc₄, hfr₄, hmem₄, -, -, -, hout₄⟩
    have k₄ : ∀ r : Fin (32 + KB C), r.val < 32 → y₄.regs r = y₃.regs r :=
      fun r hr => hout₄ r fun j => cb_ne C j r hr
    have hcand' : conjL s e = (cImgs S L)[k] := hcand.symm
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs cFr = v := ⟨_, rfl⟩
    have hc₄' : PermListAt w y₄.mem F₁ ((cImgs S L)[k]) F₂ := by
      rw [← hF₂, ← hcand']; exact hc₄
    have hF₂e : F₂ = F₁ + ConjGensW.alloc n e.length := by rw [← hF₂]; exact hfr₄
    have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
    have hcl : ((cImgs S L)[k]).length ≤ a := by
      rw [← hcand', length_conjL]; exact hea
    have r₃ : ∀ r : Fin (32 + KB C), r.val < 32 → r ≠ ii → r ≠ jj → r ≠ ps → r ≠ pe →
        r ≠ pinv → r ≠ frontier → y₄.regs r = y.regs r := by
      intro r hr d1 d2 d3 d4 d5 d6
      rw [k₄ r hr, ← r₁ r hr d1 d2 d3 d4, ← k₂ r hr]
      subst hy₃; wram_simp
    have yA₄ := (r₃ pA (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans yA
    have yb₄ := (r₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans ybeta
    have yh₄ := (r₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans yhalf
    wram_exec [hres₄, hF₂, yA₄, yb₄, yh₄]
    -- the equivalence test
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    have m₅ : ∀ a < F, y₅.mem a = y.mem a := fun a ha => by
      rw [em₅, m₄ a (by omega), m₂ a ha]
    have hcp := membership_citedPolyBound_le C.c (show n + a ≤ n + a by omega)
    obtain ⟨y₆, hy₆, hfl₆, hmem₆, -, -, -, -, hfr₆, hout₆⟩ :=
      AnyEqW.exec_rename C (ab C) (ab_injective C) hw y₅ (Y := (cImgs S L)[k]) (L := L)
        (A := a) (f := F₂)
        (by show y₅.regs aFr = F₂; subst hy₅; wram_simp)
        (by show y₅.regs aBeta = radix w; subst hy₅; wram_simp)
        (by show y₅.regs aHalf = w / 2; subst hy₅; wram_simp)
        (by show PermListAt w y₅.mem (y₅.regs aPy) _ F₂; rw [em₅]; subst hy₅; wram_simp
            exact hc₄')
        (by show PermListListAt w y₅.mem (y₅.regs aPA) L F₂; subst hy₅; wram_simp
            exact permListListAt_of_le (hLy.mono_mem fun a ha => m₅ a ha) (by omega))
        hcl hLa (hfit.of_le (by omega))
    refine WP.of_execWithin hy₆ ?_
    have k₆ : ∀ r : Fin (32 + KB C), r.val < 32 → y₆.regs r = y₅.regs r :=
      fun r hr => hout₆ r fun j => ab_ne C j r hr
    have hF₆ : y₆.regs aFr = F₂ := by rw [hfr₆]; subst hy₅; wram_simp
    have m₆ : ∀ a < F₂, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
    have r₅ : ∀ r : Fin (32 + KB C), r.val < 32 → r ≠ ii → r ≠ jj → r ≠ ps → r ≠ pe →
        r ≠ pinv → r ≠ frontier → r ≠ py → y₆.regs r = y.regs r := by
      intro r hr d1 d2 d3 d4 d5 d6 d7
      rw [k₆ r hr, ← r₃ r hr d1 d2 d3 d4 d5 d6]
      subst hy₅; wram_simp
    have hfr₅ : y₆.regs frontier = F₂ := by rw [k₆ frontier (by simp)]; subst hy₅; wram_simp
    have hpy₅ : y₆.regs py = F₁ := by rw [k₆ py (by simp)]; subst hy₅; wram_simp [hres₄]
    have hz6 := (r₅ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h0
    have ho6 := (r₅ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h1
    have hq6 := (r₅ q (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hk
    have hnext := scan_find?_take_succ (cNewP O L) (cImgs S L) k hq
    unfold scanAt at hsn
    rw [hsn] at hnext
    have hmF : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
      rw [m₆ a (by omega), m₄ a (by omega), m₂ a (by omega), hmlo a ha]
    have hkeep6 : ∀ r : Fin (32 + KB C), r.val < 4 → y₆.regs r = x.regs r := fun r hr => by
      rw [r₅ r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 12; omega))
        (Fin.ne_of_val_ne (by show r.val ≠ 13; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 14; omega))
        (Fin.ne_of_val_ne (by show r.val ≠ 15; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 16; omega))
        (Fin.ne_of_val_ne (by show r.val ≠ 4; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 17; omega))]
      exact hkeep r hr
    have hF₂hi : F₂ ≤ F + B := by rw [hF₂e]; omega
    have hFF₂ : F ≤ F₂ := by omega
    have hfl₆' : y₆.regs aFlag = if L.any (eqB O (cImgs S L)[k]) = true then 1 else 0 := hfl₆
    by_cases hnew : L.any (eqB O (cImgs S L)[k]) = true
    · -- not new: continue
      have hP : cNewP O L (cImgs S L)[k] = false := by unfold cNewP; rw [hnew]; rfl
      rw [ite_eq_left hnew] at hfl₆'
      rw [hP] at hnext
      have hnext' : scanAt (O := O) S L (k + 1) = none := by unfold scanAt; rw [hnext]; rfl
      wram_exec [hfl₆', hz6, hq6, ho6]
      refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, fun Y hY => ?_, by wram_simp [hfr₅]; omega,
        by wram_simp [hfr₅]; omega, fun a ha => by wram_simp; exact hmF a ha⟩, by wram_simp⟩
      · have n1 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
        have n2 : r ≠ q := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
        wram_simp; exact hkeep6 r hr
      · wram_simp; exact ho6
      · wram_simp; exact hz6
      · wram_simp
        rw [r₅ ns (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hns]
      · wram_simp
        rw [r₅ lim (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hlim]
      · rw [hnext']
        wram_simp
        rw [r₅ fd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hfd]
        rfl
      · rw [hnext'] at hY; exact absurd hY (by simp)
    · -- new: found
      have hnew' : L.any (eqB O (cImgs S L)[k]) = false := by simpa using hnew
      have hP : cNewP O L (cImgs S L)[k] = true := by unfold cNewP; rw [hnew']; rfl
      rw [ite_eq_right hnew] at hfl₆'
      rw [hP] at hnext
      have hnext' : scanAt (O := O) S L (k + 1) = some (cImgs S L)[k] := by
        unfold scanAt; rw [hnext]; rfl
      wram_exec [hfl₆', hz6, hq6, ho6, hpy₅]
      refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, fun Y hY => ?_, by wram_simp [hfr₅]; omega,
        by wram_simp [hfr₅]; omega, fun a ha => by wram_simp; exact hmF a ha⟩, by wram_simp⟩
      · have n1 : r ≠ fd := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
        have n2 : r ≠ ny := Fin.ne_of_val_ne (by show r.val ≠ 6; omega)
        have n3 : r ≠ q := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
        wram_simp; exact hkeep6 r hr
      · wram_simp; exact ho6
      · wram_simp; exact hz6
      · wram_simp
        rw [r₅ ns (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hns]
      · wram_simp
        rw [r₅ lim (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hlim]
      · rw [hnext']; wram_simp; simp
      · rw [hnext'] at hY
        cases hY
        wram_simp [hfr₅]
        exact hc₄'.mono_mem m₆

set_option maxHeartbeats 4000000 in
/-- **One round of the enumeration.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the
generators `S` (degree `n`) at `pS` and a list of lists `L` (`PermListListAt`, entries with at most
`a` generators) at `pA` below the frontier `f`, and `f + time C n |L| |S| a` fitting a word, the
program sets `fd` to the flag of `cNew O S L` and, if it is `some Y`, `ny` to a pointer to `Y`,
within `time C n |L| |S| a` instructions, allocating at most `|L| |S| candT` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f a : ℕ}
    {S : List (Equiv.Perm (Fin n))} {L : List (List (Equiv.Perm (Fin n)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hL : PermListListAt w x.mem (x.regs pA) L f)
    (hLa : ∀ e ∈ L, e.length ≤ a) (hfit : Fits w (f + time C n L.length S.length a)) :
    ∃ y, ExecWithin w (program C) x y (time C n L.length S.length a) ∧
      y.regs fd = (if (cNew O S L).isSome then 1 else 0) ∧
      (∀ Y, cNew O S L = some Y → PermListAt w y.mem (y.regs ny) Y (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + L.length * S.length * candT C n L.length a ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ r : Fin (32 + KB C), r.val < 4 → y.regs r = x.regs r := by
  have htime : time C n L.length S.length a = L.length * S.length * (candT C n L.length a + 2) +
      citedPolyBound C.c (n + a) + 20 := rfl
  have hpA : x.regs pA < f := by have := hL.1; omega
  have hpS : x.regs pS < f := by have := hS.1; omega
  have fA : Fits w (x.regs pA) := hfit.of_le (by omega)
  have fS : Fits w (x.regs pS) := hfit.of_le (by omega)
  have hlA : x.mem (x.regs pA) = L.length := hL.2.1
  have hlS : x.mem (x.regs pS) = S.length := hS.2.1
  have hm1 : L.length * S.length ≤ L.length * S.length * (candT C n L.length a + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have fLS : Fits w (L.length * S.length) := hfit.of_le (by omega)
  rw [htime] at hfit
  unfold program
  wram_exec [hlA, hlS]
  refine WP.name fun y hy => ?_
  have hyc : y.regs q = 0 := by subst hy; wram_simp
  have hI₀ : Inv C w x S L f (candT C n L.length a) (y.regs q) y := by
    rw [hyc]
    subst hy
    refine ⟨fun r hr => ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_,
      fun Y hY => ?_, by wram_simp [hf]; exact le_refl _, by wram_simp [hf]; omega,
      fun a _ => by wram_simp⟩
    · have n1 : r ≠ one := Fin.ne_of_val_ne (by show r.val ≠ 10; omega)
      have n2 : r ≠ zero := Fin.ne_of_val_ne (by show r.val ≠ 11; omega)
      have n3 : r ≠ fd := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
      have n4 : r ≠ ny := Fin.ne_of_val_ne (by show r.val ≠ 6; omega)
      have n5 : r ≠ q := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
      have n6 : r ≠ ln := Fin.ne_of_val_ne (by show r.val ≠ 19; omega)
      have n7 : r ≠ ns := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      have n8 : r ≠ lim := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
      wram_simp
    · wram_simp; simp [scanAt]
    · simp [scanAt] at hY
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := q) (limit := lim) (body := body C)
    (Inv C w x S L f (candT C n L.length a)) (fun y hy => hy.lim_eq)
    (body_step C hw x hbeta hhalf hS hL hLa (by rw [htime]; exact hfit)) (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hfull : scanAt (O := O) S L (L.length * S.length) = cNew O S L := by
    unfold scanAt cNew
    rw [← length_cImgs, List.take_of_length_le (le_refl _)]
  have hzfd := hIz.fd_eq
  have hzny := hIz.ny_eq
  rw [hfull] at hzfd hzny
  exact ⟨by omega, hzfd, hzny, hIz.fr_lo, hIz.fr_hi, hIz.mem_lt, hIz.keep⟩

/-- `ScanW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin (32 + KB C) → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {n f a : ℕ} {S : List (Equiv.Perm (Fin n))}
    {L : List (List (Equiv.Perm (Fin n)))} (hf : x.regs (g frontier) = f)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f)
    (hL : PermListListAt w x.mem (x.regs (g pA)) L f) (hLa : ∀ e ∈ L, e.length ≤ a)
    (hfit : Fits w (f + time C n L.length S.length a)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C n L.length S.length a) ∧
      y.regs (g fd) = (if (cNew O S L).isSome then 1 else 0) ∧
      (∀ Y, cNew O S L = some Y → PermListAt w y.mem (y.regs (g ny)) Y (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + L.length * S.length * candT C n L.length a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ r : Fin (32 + KB C), r.val < 4 → y.regs (g r) = x.regs (g r)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hbeta hhalf hS hL hLa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ScanW

end ShortestVectorLIP.WordRAM.KL90W
