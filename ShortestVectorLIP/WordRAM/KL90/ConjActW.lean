import ShortestVectorLIP.WordRAM.KL90.ConjTableW

/-!
# [KL90] stages W2–W3 on the word RAM: the conjugation actions on a list

Word-RAM (Level W) refinement of `T.map (abAct A)` (Luk93, Lemma 9.5: the images of the generators
under the action on the orbits of an abelian normal subgroup `A`, `Algorithm/KL90/AbelianAction.lean`)
and of `K.map (chi H)` (Luk93, Prop. 7.3, `Algorithm/KL90/Centralizer.lean`). Both are
`T.map (permOfFn ∘ conjFun md (orbitLabels A) (htr A))` (`ConjTableW.lean`). No result of the paper
is proved here.

## Programs

* `ConjMapW` (`16 + 32` registers: `pK 0, pl 1, ph 2, nn 3, md 4, frontier 5, res 6, …`): from a
  list `K`, labels (`FunAt`) and transversal elements, the list
  `K.map (fun g => permOfFn (conjFun md lab hs g))` (`BuildW` over `ConjTableW`).
* `ConjActW` (`16 + 80` registers: `pT 0, pA 1, nn 2, md 3, frontier 4, res 5, …`): the labels
  `orbitLabels A` (kl-w1b's `OrbitLabelsW`), the transversal elements (`HtrW`), then `ConjMapW`:
  `T.map (abAct A)` for `md = 1` (`map_abAct_eq`) and `T.map (chi A)` for `md = 0`
  (`map_chi_eq`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- The image list of the conjugation action. -/
def conjMap {n : ℕ} (md : ℕ) (lab : Fin n → Fin n) (hs : Fin n → Equiv.Perm (Fin n))
    (K : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  K.map fun g => permOfFn (conjFun md lab hs g)

/-- Lemma 9.5's images are the conjugation map of mode `1`. -/
theorem map_abAct_eq {n : ℕ} (A T : List (Equiv.Perm (Fin n))) :
    T.map (abAct A) = conjMap 1 (orbitLabels A) (htr A) T := by
  unfold conjMap abAct
  congr 1

/-- The images under `χ` are the conjugation map of mode `0`. -/
theorem map_chi_eq {n : ℕ} (H K : List (Equiv.Perm (Fin n))) :
    K.map (chi H) = conjMap 0 (orbitLabels H) (htr H) K := by
  unfold conjMap chi
  congr 1

namespace ConjMapW

/-- The bank of `ConjTableW`: register `j` is register `16 + j`. -/
def cb (j : Fin 32) : Fin 48 := ⟨16 + j.val, by omega⟩

theorem cb_injective : cb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [cb] at this; exact Fin.ext (by omega)
theorem cb_ne (j : Fin 32) (i : Fin 48) (hi : i.val < 16) : cb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [cb] at this; omega

/-- Input: the list `K` (kept). -/
abbrev pK : Fin 48 := 0
/-- Input: the labels (kept). -/
abbrev pl : Fin 48 := 1
/-- Input: the transversal elements (kept). -/
abbrev ph : Fin 48 := 2
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin 48 := 3
/-- Input: the mode (kept). -/
abbrev md : Fin 48 := 4
/-- The frontier. -/
abbrev frontier : Fin 48 := 5
/-- Output: the address of the list, the initial frontier. -/
abbrev res : Fin 48 := 6
/-- Loop index. -/
abbrev kk : Fin 48 := 7
/-- Scratch of the builder. -/
abbrev t : Fin 48 := 8
/-- Constant one. -/
abbrev one : Fin 48 := 9
/-- The address of the new entry. -/
abbrev out : Fin 48 := 10
/-- The length of `K`. -/
abbrev len : Fin 48 := 11
/-- The current element. -/
abbrev cg : Fin 48 := 12
/-- Bank register `ConjTableW.pg`. -/
abbrev c0 : Fin 48 := 16
/-- Bank register `ConjTableW.pl`. -/
abbrev c1 : Fin 48 := 17
/-- Bank register `ConjTableW.ph`. -/
abbrev c2 : Fin 48 := 18
/-- Bank register `ConjTableW.nn`. -/
abbrev c3 : Fin 48 := 19
/-- Bank register `ConjTableW.md`. -/
abbrev c4 : Fin 48 := 20
/-- Bank register `ConjTableW.frontier`. -/
abbrev c5 : Fin 48 := 21
/-- Bank register `ConjTableW.res`. -/
abbrev c6 : Fin 48 := 22

/-- One entry: the action of the element `kk` of `K`. -/
def step : Code .standard 48 := ram[
  cg ← pK + one; cg ← cg + kk; cg ← *cg;
  c0 ← cg; c1 ← pl; c2 ← ph; c3 ← nn; c4 ← md; c5 ← frontier;
  ⟪ConjTableW.program.rename cb⟫; out ← c6; frontier ← c5 ]

/-- **The conjugation map** `conjMap md lab hs K`. -/
def program : Code .standard 48 := ram[
  one ← #1; res ← frontier; len ← *pK; *res ← len; t ← res + one; frontier ← t + len; kk ← #0;
  ⟪BuildW.loop step res kk t one out len⟫ ]

/-- The instruction bound of one entry. -/
def stepTime (n : ℕ) : ℕ := ConjTableW.time n + 12

/-- The instruction bound for degree `n` and `k = |K|`. -/
def time (n k : ℕ) : ℕ := k * (stepTime n + 6) + 2 + 7

/-- The cells allocated. -/
def alloc (n k : ℕ) : ℕ := 1 + k + k * ConjTableW.alloc n

/-- The registers kept by the entries. -/
def Keep (q : Fin 48) : Prop :=
  q = pK ∨ q = pl ∨ q = ph ∨ q = nn ∨ q = md ∨ q = res ∨ q = one ∨ q = len

theorem keep_lt {q : Fin 48} (hq : Keep q ∨ q = kk) :
    q.val < 16 ∧ q ≠ cg ∧ q ≠ out ∧ q ≠ frontier ∧ q ≠ t := by
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide

set_option maxHeartbeats 4000000 in
/-- **One entry** of `ConjMapW`. -/
theorem step_exec {w : ℕ} (y : Data 48) {n F₀ j M₀ : ℕ} {K : List (Equiv.Perm (Fin n))}
    {lab : Fin n → Fin n} {hs : Fin n → Equiv.Perm (Fin n)}
    (hj : j < K.length) (hkk : y.regs kk = j) (hfr : y.regs frontier = F₀) (hnn : y.regs nn = n)
    (hmd : y.regs md = M₀) (h1 : y.regs one = 1)
    (hK : PermListAt w y.mem (y.regs pK) K F₀) (hl : FunAt y.mem (y.regs pl) lab F₀)
    (hh : PermListAt w y.mem (y.regs ph) ((List.finRange n).map hs) F₀)
    (hfit : Fits w (F₀ + ConjTableW.alloc n)) :
    ∃ z, ExecWithin w step y z (stepTime n) ∧ (∀ q, Keep q ∨ q = kk → z.regs q = y.regs q) ∧
      F₀ ≤ z.regs out ∧ PermAt w z.mem (z.regs out) (permOfFn (conjFun M₀ lab hs K[j]))
        (z.regs frontier) ∧
      z.regs frontier ≤ F₀ + ConjTableW.alloc n ∧ (∀ a < F₀, z.mem a = y.mem a) := by
  have hKf := hK.1
  have hKj := hK.2.2 j hj
  have fp : Fits w (y.regs pK + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (y.regs pK + 1 + j) := hfit.of_le (by omega)
  unfold step stepTime
  wram_exec [h1, hkk]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (ConjTableW.exec (w := w) (y₁.comap cb) (n := n) (f := F₀) (M₀ := M₀) (g := K[j])
      (lab := lab) (hs := hs)
      (by show y₁.regs c5 = F₀; subst hy₁; wram_simp [hfr])
      (by show y₁.regs c3 = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs c4 = M₀; subst hy₁; wram_simp [hmd])
      (by show PermAt w y₁.mem (y₁.regs c0) K[j] F₀; subst hy₁; wram_simp [h1, hkk]; exact hKj)
      (by show FunAt y₁.mem (y₁.regs c1) lab F₀; subst hy₁; wram_simp; exact hl)
      (by show PermListAt w y₁.mem (y₁.regs c2) _ F₀; subst hy₁; wram_simp; exact hh)
      hfit)
    renamed cb_injective with y₂ ⟨⟨hP₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 48, q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => cb_ne k q hq
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs c6 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs c5 = v := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem R (permOfFn (conjFun M₀ lab hs K[j])) F₁ := by
    rw [← hR, ← hF₁]; exact hP₂
  have hlo₂' : F₀ ≤ R := by rw [← hR]; exact hlo₂
  have hhi₂' : F₁ ≤ F₀ + ConjTableW.alloc n := by rw [← hF₁]; exact hhi₂
  wram_exec [hR, hF₁]
  refine ⟨fun q hq => ?_, by wram_simp; omega, by wram_simp; exact hP₂', by wram_simp; omega,
    fun a ha => ?_⟩
  · obtain ⟨a1, a2, a3, a4, -⟩ := keep_lt hq
    wram_simp
    rw [k₂ q a1]
    have e1 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e2 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e3 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e4 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e5 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e6 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    subst hy₁; wram_simp
  · wram_simp
    rw [hmem₂ a ha, em₁]

set_option maxHeartbeats 4000000 in
/-- **The conjugation map.** With `K` (`PermListAt`, degree `n` in `nn`) at `pK`, labels `lab`
(`FunAt`) at `pl` and the transversal elements `(List.finRange n).map hs` at `ph`, below the
frontier `f`, the mode `M₀` in `md`, and `f + alloc n |K|` fitting a word, the program writes
`conjMap M₀ lab hs K` (`PermListAt`) at `res = f`, within `time n |K|` instructions. -/
theorem exec {w : ℕ} (x : Data 48) {n f M₀ : ℕ} {K : List (Equiv.Perm (Fin n))}
    {lab : Fin n → Fin n} {hs : Fin n → Equiv.Perm (Fin n)} (hf : x.regs frontier = f)
    (hnn : x.regs nn = n) (hmd : x.regs md = M₀) (hK : PermListAt w x.mem (x.regs pK) K f)
    (hl : FunAt x.mem (x.regs pl) lab f)
    (hh : PermListAt w x.mem (x.regs ph) ((List.finRange n).map hs) f)
    (hfit : Fits w (f + alloc n K.length)) :
    ∃ y, ExecWithin w program x y (time n K.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (conjMap M₀ lab hs K) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n K.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pK = x.regs pK ∧ y.regs pl = x.regs pl ∧ y.regs ph = x.regs ph ∧
      y.regs nn = n ∧ y.regs md = M₀ := by
  have hal : alloc n K.length = 1 + K.length + K.length * ConjTableW.alloc n := rfl
  have hKf := hK.1
  have hKl := hK.2.1
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hKl]
  refine WP.name fun x₁ hx₁ => ?_
  have hres₁ : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have hone₁ : x₁.regs one = 1 := by subst hx₁; wram_simp
  have hlen₁ : x₁.regs len = K.length := by subst hx₁; wram_simp [hKl]
  have hkk₁ : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have hfr₁ : x₁.regs frontier = f + 1 + K.length := by subst hx₁; wram_simp [hf, hKl]
  have hhdr₁ : x₁.mem f = K.length := by subst hx₁; wram_simp [hf, hKl]
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp [hf]
  have hpK₁ : x₁.regs pK = x.regs pK := by subst hx₁; wram_simp
  have hpl₁ : x₁.regs pl = x.regs pl := by subst hx₁; wram_simp
  have hph₁ : x₁.regs ph = x.regs ph := by subst hx₁; wram_simp
  have hnn₁ : x₁.regs nn = n := by subst hx₁; wram_simp [hnn]
  have hmd₁ : x₁.regs md = M₀ := by subst hx₁; wram_simp [hmd]
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec (step := step) (res := res) (kk := kk) (t := t)
    (one := one) (out := out) (len := len) (frontier := frontier) (keep := Keep) x₁
    (N := n) (F := fun k => if h : k < K.length then permOfFn (conjFun M₀ lab hs K[k]) else 1)
    (w := w) (f := f) (L := K.length) (A := ConjTableW.alloc n) (T := stepTime n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (fun q hq => (keep_lt (Or.inl hq)).2.2.2.2)
    (fun q hq e => by subst e; rcases hq with h | h | h | h | h | h | h | h <;> cases h)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hres₁ hone₁ hlen₁ hkk₁ hfr₁ hhdr₁ (hfit.of_le (by omega))
    (fun j y hy hj => by
      have kq : ∀ q, Keep q → y.regs q = x₁.regs q := hy.keep_eq
      have hF₀ := hy.fr_lo
      have hF₀' := hy.fr_hi
      have hjA : (j + 1) * ConjTableW.alloc n ≤ K.length * ConjTableW.alloc n :=
        Nat.mul_le_mul_right _ hj
      have hexp : (j + 1) * ConjTableW.alloc n = j * ConjTableW.alloc n + ConjTableW.alloc n := by
        ring
      have mlo : ∀ a < f, y.mem a = x.mem a := fun a ha => (hy.mem_lt a ha).trans (hm₁ a ha)
      obtain ⟨z, hz, hkz, hlo, hP, hfhi, hmz⟩ :=
        step_exec (w := w) y (n := n) (F₀ := y.regs frontier) (j := j) (M₀ := M₀) (K := K)
          (lab := lab) (hs := hs) hj hy.kk_eq rfl
          ((kq nn (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hnn₁)
          ((kq md (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hmd₁)
          ((kq one (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans
            hone₁)
          (by rw [kq pK (Or.inl rfl), hpK₁]; exact (hK.mono_mem mlo).mono (by omega))
          (by rw [kq pl (Or.inr (Or.inl rfl)), hpl₁]; exact (hl.mono_mem mlo).mono (by omega))
          (by rw [kq ph (Or.inr (Or.inr (Or.inl rfl))), hph₁]
              exact (hh.mono_mem mlo).mono (by omega))
          (hfit.of_le (by omega))
      refine ⟨z, hz, fun q hq => hkz q (Or.inl hq), (hkz kk (Or.inr rfl)).trans hy.kk_eq, hlo,
        ?_, hfhi, hmz⟩
      show PermAt w z.mem (z.regs out)
        (if h : j < K.length then permOfFn (conjFun M₀ lab hs K[j]) else 1) (z.regs frontier)
      rw [dite_eq_left hj]
      exact hP)
  refine WP.of_execWithin hz ?_
  have hpl : PermListAt w z.mem f (conjMap M₀ lab hs K) (z.regs frontier) :=
    hI.permListAt (by simp [conjMap]) (fun k hk => by
      simp only [conjMap, List.length_map] at hk
      simp only [conjMap, List.getElem_map]
      rw [dite_eq_left hk])
  refine ⟨by omega, ?_, hpl, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI.keep_eq res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hres₁]
  · have := hI.fr_hi; omega
  · rw [hI.mem_lt a ha, hm₁ a ha]
  · rw [hI.keep_eq pK (Or.inl rfl), hpK₁]
  · rw [hI.keep_eq pl (Or.inr (Or.inl rfl)), hpl₁]
  · rw [hI.keep_eq ph (Or.inr (Or.inr (Or.inl rfl))), hph₁]
  · rw [hI.keep_eq nn (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hnn₁]
  · rw [hI.keep_eq md (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hmd₁]

end ConjMapW

end ShortestVectorLIP.WordRAM.KL90W

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace ConjActW

/-- The bank of `OrbitLabelsW`: register `j` is register `16 + j`. -/
def olb (j : Fin 80) : Fin 96 := ⟨16 + j.val, by omega⟩
/-- The bank of `HtrW` (the same cells). -/
def hb (j : Fin 67) : Fin 96 := ⟨16 + j.val, by omega⟩
/-- The bank of `ConjMapW` (the same cells). -/
def mb (j : Fin 48) : Fin 96 := ⟨16 + j.val, by omega⟩

theorem olb_injective : olb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [olb] at this; exact Fin.ext (by omega)
theorem hb_injective : hb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [hb] at this; exact Fin.ext (by omega)
theorem mb_injective : mb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [mb] at this; exact Fin.ext (by omega)
theorem olb_ne (j : Fin 80) (i : Fin 96) (hi : i.val < 16) : olb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [olb] at this; omega
theorem hb_ne (j : Fin 67) (i : Fin 96) (hi : i.val < 16) : hb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [hb] at this; omega
theorem mb_ne (j : Fin 48) (i : Fin 96) (hi : i.val < 16) : mb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [mb] at this; omega

/-- Input: the list `T` to act on (kept). -/
abbrev pT : Fin 96 := 0
/-- Input: the subgroup `A` (kept). -/
abbrev pA : Fin 96 := 1
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin 96 := 2
/-- Input: the mode (`1`: Lemma 9.5, `0`: `χ`; kept). -/
abbrev md : Fin 96 := 3
/-- The frontier. -/
abbrev frontier : Fin 96 := 4
/-- Output: the address of the list. -/
abbrev res : Fin 96 := 5
/-- The address of the labels. -/
abbrev plab : Fin 96 := 6
/-- The address of the transversal elements. -/
abbrev phs : Fin 96 := 7
/-- Bank register 0. -/
abbrev b0 : Fin 96 := 16
/-- Bank register 1. -/
abbrev b1 : Fin 96 := 17
/-- Bank register 2. -/
abbrev b2 : Fin 96 := 18
/-- Bank register 3. -/
abbrev b3 : Fin 96 := 19
/-- Bank register 4. -/
abbrev b4 : Fin 96 := 20
/-- Bank register 5. -/
abbrev b5 : Fin 96 := 21
/-- Bank register 6. -/
abbrev b6 : Fin 96 := 22

/-- **The conjugation actions on a list**: `conjMap md (orbitLabels A) (htr A) T`. -/
def program : Code .standard 96 := ram[
  b0 ← pA; b1 ← nn; b2 ← frontier; ⟪OrbitLabelsW.program.rename olb⟫; plab ← b3; frontier ← b2;
  b0 ← pA; b1 ← plab; b2 ← nn; b3 ← frontier; ⟪HtrW.program.rename hb⟫; phs ← b4;
  frontier ← b3;
  b0 ← pT; b1 ← plab; b2 ← phs; b3 ← nn; b4 ← md; b5 ← frontier;
  ⟪ConjMapW.program.rename mb⟫; res ← b6; frontier ← b5 ]

/-- The instruction bound for degree `n`, `a = |A|` and `t = |T|`. -/
def time (n a t : ℕ) : ℕ :=
  OrbitLabelsW.time n a + HtrW.time n a + ConjMapW.time n t + 30

/-- The cells allocated. -/
def alloc (n a t : ℕ) : ℕ := OrbitLabelsW.alloc n a + HtrW.alloc n + ConjMapW.alloc n t

set_option maxHeartbeats 4000000 in
/-- **The conjugation actions on a list.** With `T`, `A` (`PermListAt`, degree `n` in `nn`) at
`pT`, `pA` below the frontier `f`, the mode `M₀` in `md`, and `f + alloc n |A| |T|` fitting a word,
the program writes `conjMap M₀ (orbitLabels A) (htr A) T` (`PermListAt`; `T.map (abAct A)` for
`M₀ = 1`, `T.map (chi A)` for `M₀ = 0`) at `res`, within `time n |A| |T|` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 96) {n f M₀ : ℕ} {T A : List (Equiv.Perm (Fin n))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hmd : x.regs md = M₀)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hA : PermListAt w x.mem (x.regs pA) A f)
    (hfit : Fits w (f + alloc n A.length T.length)) :
    ∃ y, ExecWithin w program x y (time n A.length T.length) ∧
      PermListAt w y.mem (y.regs res) (conjMap M₀ (orbitLabels A) (htr A) T) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc n A.length T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pT = x.regs pT ∧ y.regs pA = x.regs pA ∧
      y.regs nn = n ∧ y.regs md = M₀ := by
  have hal : alloc n A.length T.length =
      OrbitLabelsW.alloc n A.length + HtrW.alloc n + ConjMapW.alloc n T.length := rfl
  unfold program time
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (OrbitLabelsW.exec (w := w) (y₁.comap olb) (M := n) (f := f) (S := A)
      (by show y₁.regs b2 = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs b1 = n; subst hy₁; wram_simp [hnn])
      (by show PermListAt w y₁.mem (y₁.regs b0) A f; subst hy₁; wram_simp; exact hA)
      (hfit.of_le (by omega)))
    renamed olb_injective with y₂ ⟨⟨hL₂, hlo₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 96, q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => olb_ne k q hq
  obtain ⟨Pl, hPl⟩ : ∃ v, y₂.regs b3 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b2 = v := ⟨_, rfl⟩
  have hL₂' : FunAt y₂.mem Pl (orbitLabels A) F₁ := by rw [← hPl, ← hF₁]; exact hL₂
  have hlo₂' : f ≤ Pl := by rw [← hPl]; exact hlo₂
  have hhi₂' : F₁ ≤ f + OrbitLabelsW.alloc n A.length := by rw [← hF₁]; exact hhi₂
  have hF₁lo : f ≤ F₁ := by have := hL₂'.1; omega
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have r₁ : ∀ q : Fin 96, q.val < 16 → y₁.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e2 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e3 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    subst hy₁; wram_simp
  have y₂pA : y₂.regs pA = x.regs pA := (k₂ pA (by simp)).trans (r₁ pA (by simp))
  have y₂nn : y₂.regs nn = n := ((k₂ nn (by simp)).trans (r₁ nn (by simp))).trans hnn
  wram_exec [hPl, hF₁, y₂pA, y₂nn]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (HtrW.exec (w := w) hw (y₃.comap hb) (n := n) (f := F₁) (H := A)
      (by show y₃.regs b3 = F₁; subst hy₃; wram_simp [hF₁])
      (by show y₃.regs b2 = n; subst hy₃; wram_simp [y₂nn])
      (by show PermListAt w y₃.mem (y₃.regs b0) A F₁; subst hy₃; wram_simp [y₂pA]
          exact (hA.mono_mem m₂).mono hF₁lo)
      (by show FunAt y₃.mem (y₃.regs b1) (orbitLabels A) F₁; subst hy₃; wram_simp [hPl]
          exact hL₂')
      (hfit.of_le (by omega)))
    renamed hb_injective with y₄ ⟨⟨hres₄, hH₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin 96, q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => hb_ne k q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs b3 = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs b4 = F₁ := hres₄
  have hH₄' : PermListAt w y₄.mem F₁ ((List.finRange n).map (htr A)) F₂ := by
    rw [← hF₂]; exact hH₄
  have hhi₄' : F₂ ≤ F₁ + HtrW.alloc n := by rw [← hF₂]; exact hhi₄
  have hF₂lo : F₁ ≤ F₂ := by have := hH₄'.1; omega
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have r₃ : ∀ q : Fin 96, q.val < 16 → q ≠ plab → q ≠ frontier → y₃.regs q = x.regs q := by
    intro q hq e1 e2
    have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e4 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e5 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e6 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    rw [← r₁ q hq, ← k₂ q hq]; subst hy₃; wram_simp
  have r₄ : ∀ q : Fin 96, q.val < 16 → q ≠ plab → q ≠ frontier → y₄.regs q = x.regs q :=
    fun q hq e1 e2 => (k₄ q hq).trans (r₃ q hq e1 e2)
  have y₄pl : y₄.regs plab = Pl := by rw [k₄ plab (by simp)]; subst hy₃; wram_simp [hPl]
  have r₄T := r₄ pT (by simp) (by decide) (by decide)
  have r₄n : y₄.regs nn = n := (r₄ nn (by simp) (by decide) (by decide)).trans hnn
  have r₄m : y₄.regs md = M₀ := (r₄ md (by simp) (by decide) (by decide)).trans hmd
  wram_exec [hres₄', hF₂, y₄pl, r₄T, r₄n, r₄m]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have m₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [em₅, m₄ a (by omega), m₂ a ha]
  wram_call (ConjMapW.exec (w := w) (y₅.comap mb) (n := n) (f := F₂) (M₀ := M₀) (K := T)
      (lab := orbitLabels A) (hs := htr A)
      (by show y₅.regs b5 = F₂; subst hy₅; wram_simp [hF₂])
      (by show y₅.regs b3 = n; subst hy₅; wram_simp [r₄n])
      (by show y₅.regs b4 = M₀; subst hy₅; wram_simp [r₄m])
      (by show PermListAt w y₅.mem (y₅.regs b0) T F₂
          have e : y₅.regs b0 = x.regs pT := by subst hy₅; wram_simp [r₄T]
          rw [e]; exact (hT.mono_mem m₅).mono (by omega))
      (by show FunAt y₅.mem (y₅.regs b1) (orbitLabels A) F₂
          have e : y₅.regs b1 = Pl := by subst hy₅; wram_simp [y₄pl]
          rw [e, em₅]; exact (hL₂'.mono_mem m₄).mono hF₂lo)
      (by show PermListAt w y₅.mem (y₅.regs b2) ((List.finRange n).map (htr A)) F₂
          have e : y₅.regs b2 = F₁ := by subst hy₅; wram_simp [hres₄']
          rw [e, em₅]; exact hH₄')
      (hfit.of_le (by omega)))
    renamed mb_injective with y₆ ⟨⟨hres₆, hM₆, hhi₆, hmem₆, -, -, -, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin 96, q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => mb_ne k q hq
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs b5 = v := ⟨_, rfl⟩
  have hres₆' : y₆.regs b6 = F₂ := hres₆
  have hM₆' : PermListAt w y₆.mem F₂ (conjMap M₀ (orbitLabels A) (htr A) T) F₃ := by
    rw [← hF₃]; exact hM₆
  have hhi₆' : F₃ ≤ F₂ + ConjMapW.alloc n T.length := by rw [← hF₃]; exact hhi₆
  have r₅ : ∀ q : Fin 96, q.val < 16 → q ≠ plab → q ≠ phs → q ≠ frontier →
      y₆.regs q = x.regs q := by
    intro q hq e1 e2 e3
    rw [k₆ q hq, ← r₄ q hq e1 e3]
    have e4 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e5 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e6 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e7 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e8 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e9 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    subst hy₅; wram_simp
  wram_exec [hres₆', hF₃]
  refine ⟨by wram_simp; exact hM₆', by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmem₆ a (by omega), m₅ a ha]
  · wram_simp; exact r₅ pT (by simp) (by decide) (by decide) (by decide)
  · wram_simp; exact r₅ pA (by simp) (by decide) (by decide) (by decide)
  · wram_simp; exact (r₅ nn (by simp) (by decide) (by decide) (by decide)).trans hnn
  · wram_simp; exact (r₅ md (by simp) (by decide) (by decide) (by decide)).trans hmd

/-- **The conjugation actions on a list, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (gr : Fin 96 → Fin r) (hgr : gr.Injective)
    (x : Data r) {n f M₀ : ℕ} {T A : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n) (hmd : x.regs (gr md) = M₀)
    (hT : PermListAt w x.mem (x.regs (gr pT)) T f) (hA : PermListAt w x.mem (x.regs (gr pA)) A f)
    (hfit : Fits w (f + alloc n A.length T.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n A.length T.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (conjMap M₀ (orbitLabels A) (htr A) T)
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc n A.length T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pT) = x.regs (gr pT) ∧
      y.regs (gr pA) = x.regs (gr pA) ∧ y.regs (gr nn) = n ∧ y.regs (gr md) = M₀ ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hnn hmd hT hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ConjActW

end ShortestVectorLIP.WordRAM.KL90W
