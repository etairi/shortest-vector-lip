import ShortestVectorLIP.WordRAM.Bab16.WGlueC

/-!
# [Bab16], route A, stage 2: the input conversion

The conversion of two vertex-colored graphs `Γ`, `Δ` in the format of the contract
`WordRAM.GraphIsoCode` (`WordRAM.ColoredGraphAt`, pointers in `inA`, `inB`) into the first
environment of the abstract machine, `[babInput Γ Δ]` (`Bab16.babInput`,
`docs/notes/Bab16-color-handoff.md`): set the constant registers, copy the colors of both graphs
into one table (`colorList Γ Δ`, by `gCopy`), convert each graph (`graphC`, with the color keys
found by equality comparisons only), and build the input pair and the environment cell
(`glueC_spec`). Colors need not fit a word: they are only loaded, stored and compared. It runs
within `glueTime Γ.n Δ.n` instructions, quadratic in `Γ.n + Δ.n`. No numbered lemma of the paper
corresponds to this file; it serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### The color table -/

theorem colorList_getElem_left {Γ Δ : Algorithm.ColoredGraph} {i : ℕ} (hi : i < Γ.n)
    (h : i < (Bab16.colorList Γ Δ).length) : (Bab16.colorList Γ Δ)[i] = Γ.color ⟨i, hi⟩ := by
  simp [Bab16.colorList, hi]

theorem colorList_getElem_right {Γ Δ : Algorithm.ColoredGraph} {j : ℕ} (hj : j < Δ.n)
    (h : Γ.n + j < (Bab16.colorList Γ Δ).length) :
    (Bab16.colorList Γ Δ)[Γ.n + j] = Δ.color ⟨j, hj⟩ := by
  simp [Bab16.colorList]

/-- A graph stays valid when the memory below its bound is unchanged and the bound grows. -/
theorem ColoredGraphAt.frame {m m' : ℕ → ℕ} {p f f' : ℕ} {G : Algorithm.ColoredGraph}
    (h : ColoredGraphAt m p G f) (hm : ∀ a < f, m' a = m a) (hf : f ≤ f') :
    ColoredGraphAt m' p G f' := by
  obtain ⟨h1, h2⟩ := ColoredGraphAt.mono_mem h hm
  exact ⟨by omega, h2⟩

/-! ### The conversion -/

/-- **The input conversion**: the constants `one`, `zero`; the color table at the frontier; both
graphs as pairs `(n, colored string)`; the input pair and the environment cell `[→input, 0]`,
whose address is left in `envR`. -/
def glueC : Code .standard R := ram[
  one ← #1; zero ← #0;
  t0 ← *inA; t1 ← *inB; t10 ← frontier; t13 ← t0 + t1; t13 ← t10 + t13; frontier ← t13;
  t3 ← t0 * t0; t3 ← t3 + one; t3 ← inA + t3; t4 ← t10; t5 ← t0; ⟪gCopy⟫;
  t3 ← t1 * t1; t3 ← t3 + one; t3 ← inB + t3; t4 ← t10 + t0; t5 ← t1; ⟪gCopy⟫;
  t11 ← inA; t12 ← zero; ⟪graphC⟫; t15 ← t7;
  t11 ← inB; t12 ← *inA; ⟪graphC⟫;
  t13 ← frontier; *t13 ← t15; t14 ← t13 + one; *t14 ← t7;
  t14 ← t14 + one; *t14 ← t13; t9 ← t14 + one; *t9 ← zero; envR ← t14; frontier ← t9 + one ]

/-- The instruction bound of the conversion of graphs on `a` and `b` vertices. -/
def glueTime (a b : ℕ) : ℕ := graphTime (a + b) a + graphTime (a + b) b + 7 * (a + b) + 60

/-- **The input conversion.** From two vertex-colored graphs `Γ` at `inA` and `Δ` at `inB` below
the frontier `f`, with the radix in `beta`, `glueC` leaves the environment `[babInput Γ Δ]` at
`envR`, within `glueTime Γ.n Δ.n` instructions, allocating at the frontier only and keeping
`inA`, `inB`, `beta` and `half`; the constant registers then hold their values (`Glob`). -/
theorem glueC_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} {f : ℕ} {Γ Δ : Algorithm.ColoredGraph}
    (hb : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hΓ : ColoredGraphAt x.mem (x.regs inA) Γ f) (hΔ : ColoredGraphAt x.mem (x.regs inB) Δ f)
    (hfit : Fits w (f + glueTime Γ.n Δ.n)) :
    ∃ y, ExecWithin w glueC x y (glueTime Γ.n Δ.n) ∧ Glob w y ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + glueTime Γ.n Δ.n ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      (∀ j ∈ [inA, inB, beta, half], y.regs j = x.regs j) ∧
      EnvRep w y.mem (y.regs frontier) [⟨Bab16.Ty.babInput, Bab16.babInput Γ Δ⟩] (y.regs envR) := by
  obtain ⟨pa, hpa⟩ : ∃ p, x.regs inA = p := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ p, x.regs inB = p := ⟨_, rfl⟩
  rw [hpa] at hΓ
  rw [hpb] at hΔ
  have hΓ₀ := hΓ
  have hΔ₀ := hΔ
  obtain ⟨hΓf, hΓn, -, hΓc⟩ := hΓ
  obtain ⟨hΔf, hΔn, -, hΔc⟩ := hΔ
  have hLlen : (Bab16.colorList Γ Δ).length = Γ.n + Δ.n := Bab16.length_colorList Γ Δ
  have hGA := graphTime_ge (Γ.n + Δ.n) Γ.n
  have hGB := graphTime_ge (Γ.n + Δ.n) Δ.n
  have hF : ∀ v, v ≤ f + glueTime Γ.n Δ.n → Fits w v := fun v hv => hfit.of_le hv
  have hf0 : 0 < f := by omega
  have hw1 : Fits w 1 := by
    show 1 < 2 ^ w
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw0 : Fits w 0 := hw1.of_le (by omega)
  have hGT : glueTime Γ.n Δ.n = graphTime (Γ.n + Δ.n) Γ.n + graphTime (Γ.n + Δ.n) Δ.n +
      7 * (Γ.n + Δ.n) + 60 := rfl
  unfold glueC
  wram_exec [hpa, hpb, hΓn, hΔn, hf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hg₁ : Glob w x₁ := by
    subst hx₁
    exact ⟨by wram_simp [hb], by wram_simp, by wram_simp, by wram_simp; omega⟩
  wram_call (gCopy_spec hg₁ (s := pa + (Γ.n * Γ.n + 1)) (d := f) (n := Γ.n)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by omega)
    (hF _ (by omega))) with x₂ ⟨hc₂, hm₂, hr₂⟩
  have h2 : ∀ j : Fin R, j ≠ t6 → j ≠ t13 → j ≠ t14 → x₂.regs j = x₁.regs j := hr₂
  have h2o : x₂.regs one = 1 := by rw [h2 one (by decide) (by decide) (by decide)]; exact hg₁.2.1
  have h2t0 : x₂.regs t0 = Γ.n := by
    rw [h2 t0 (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  have h2t1 : x₂.regs t1 = Δ.n := by
    rw [h2 t1 (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  have h2t10 : x₂.regs t10 = f := by
    rw [h2 t10 (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  have h2pb : x₂.regs inB = pb := by
    rw [h2 inB (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpb]
  wram_exec [h2o, h2t0, h2t1, h2t10, h2pb, hF]
  refine WP.name fun x₃ hx₃ => ?_
  have hx₃m : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hg₃ : Glob w x₃ := by
    subst hx₃
    refine ⟨by wram_simp [h2 beta (by decide) (by decide) (by decide), hg₁.1], by wram_simp [h2o],
      by wram_simp [h2 zero (by decide) (by decide) (by decide), hg₁.2.2.1], ?_⟩
    wram_simp [h2 frontier (by decide) (by decide) (by decide)]
    exact hg₁.2.2.2
  wram_call (gCopy_spec hg₃ (s := pb + (Δ.n * Δ.n + 1)) (d := f + Γ.n) (n := Δ.n)
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by omega)
    (hF _ (by omega))) with x₄ ⟨hc₄, hm₄, hr₄⟩
  have h4 : ∀ j : Fin R, j ≠ t6 → j ≠ t13 → j ≠ t14 → x₄.regs j = x₃.regs j := hr₄
  have hk₄ : ∀ j : Fin R, j ∈ [inA, inB, beta, half, one, zero, t0, t10, frontier] →
      x₄.regs j = x₁.regs j := by
    intro j hj
    have hne : j ≠ t6 ∧ j ≠ t13 ∧ j ≠ t14 ∧ j ≠ t3 ∧ j ≠ t4 ∧ j ≠ t5 := by
      revert j; decide
    obtain ⟨n6, n13, n14, n3, n4, n5⟩ := hne
    rw [h4 j n6 n13 n14]
    subst hx₃
    wram_simp [h2 j n6 n13 n14]
  have h4m : ∀ a < f, x₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (Or.inl (by omega)), hx₃m, hm₂ a (Or.inl ha), hx₁m]
  have htab : ∀ (i : ℕ) (hi : i < (Bab16.colorList Γ Δ).length),
      x₄.mem (f + i) = (Bab16.colorList Γ Δ)[i] := by
    intro i hi
    by_cases hiA : i < Γ.n
    · rw [hm₄ (f + i) (Or.inl (by omega)), hx₃m, hc₂ i hiA, hx₁m, colorList_getElem_left hiA,
        show pa + (Γ.n * Γ.n + 1) + i = pa + 1 + Γ.n * Γ.n + i by omega]
      exact hΓc ⟨i, hiA⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = Γ.n + j := ⟨i - Γ.n, by omega⟩
      have hj : j < Δ.n := by omega
      rw [show f + (Γ.n + j) = f + Γ.n + j by omega, hc₄ j hj, hx₃m, hm₂ _ (Or.inl (by omega)),
        hx₁m, colorList_getElem_right hj,
        show pb + (Δ.n * Δ.n + 1) + j = pb + 1 + Δ.n * Δ.n + j by omega]
      exact hΔc ⟨j, hj⟩
  have h4pa : x₄.regs inA = pa := by
    rw [hk₄ inA (by decide)]; subst hx₁; wram_simp [hpa]
  have h4z : x₄.regs zero = 0 := by rw [hk₄ zero (by decide)]; exact hg₁.2.2.1
  wram_exec [h4pa, h4z]
  refine WP.name fun x₅ hx₅ => ?_
  have hx₅m : x₅.mem = x₄.mem := by subst hx₅; rfl
  have hf₅ : x₅.regs frontier = f + (Γ.n + Δ.n) := by
    subst hx₅; wram_simp [hk₄ frontier (by decide)]; subst hx₁; wram_simp
  have hg₅ : Glob w x₅ := by
    subst hx₅
    exact ⟨by wram_simp [hk₄ beta (by decide), hg₁.1], by wram_simp [hk₄ one (by decide), hg₁.2.1],
      by wram_simp [h4z], by wram_simp [hk₄ frontier (by decide)]; exact hg₁.2.2.2⟩
  have h5t10 : x₅.regs t10 = f := by
    subst hx₅; wram_simp [hk₄ t10 (by decide)]; subst hx₁; wram_simp
  wram_call (graphC_spec hw hg₅ (Γ := Γ) (Δ := Δ) (G := Γ) (p := pa) (C := f) (off := 0)
    (by subst hx₅; wram_simp) h5t10 (by subst hx₅; wram_simp)
    (by rw [hf₅, hx₅m]; exact ColoredGraphAt.frame hΓ₀ h4m (by omega))
    (fun i hi => by rw [hx₅m]; exact htab i hi) (by rw [hf₅, hLlen]) (by omega)
    (fun u => by
      rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), colorList_getElem_left u.2])
    (by rw [hf₅]; exact hF _ (by omega))) with y₁ ⟨hy₁f, hy₁f', hy₁m, hy₁r, hy₁v⟩
  rw [hf₅] at hy₁f hy₁f' hy₁m
  have hk₁ : ∀ j : Fin R, j ∈ [inA, inB, beta, half, one, zero, t10, t15] →
      y₁.regs j = x₄.regs j := by
    intro j hj
    have hne : 16 ≤ j.val ∧ j ∉ gWG ∧ j ≠ t11 ∧ j ≠ t12 := by revert j; decide
    obtain ⟨n16, nW, n11, n12⟩ := hne
    rw [hy₁r j n16 nW]
    subst hx₅
    wram_simp
  have hy₁pa : y₁.mem pa = Γ.n := by
    rw [hy₁m pa (by omega), hx₅m, h4m pa (by omega)]; exact hΓn
  have h1pb : y₁.regs inB = pb := by
    rw [hk₁ inB (by decide), hk₄ inB (by decide)]; subst hx₁; wram_simp [hpb]
  have h1pa : y₁.regs inA = pa := by rw [hk₁ inA (by decide), h4pa]
  wram_exec [h1pb, h1pa, hy₁pa]
  refine WP.name fun x₆ hx₆ => ?_
  have hx₆m : x₆.mem = y₁.mem := by subst hx₆; rfl
  have hf₆ : x₆.regs frontier = y₁.regs frontier := by subst hx₆; wram_simp
  have hg₆ : Glob w x₆ := by
    subst hx₆
    exact ⟨by wram_simp [hk₁ beta (by decide), hk₄ beta (by decide), hg₁.1],
      by wram_simp [hk₁ one (by decide), hk₄ one (by decide), hg₁.2.1],
      by wram_simp [hk₁ zero (by decide), h4z], by wram_simp; omega⟩
  have h6m : ∀ a < f, x₆.mem a = x.mem a := fun a ha => by
    rw [hx₆m, hy₁m a (by omega), hx₅m, h4m a ha]
  wram_call (graphC_spec hw hg₆ (Γ := Γ) (Δ := Δ) (G := Δ) (p := pb) (C := f) (off := Γ.n)
    (by subst hx₆; wram_simp)
    (by subst hx₆; wram_simp [hk₁ t10 (by decide), h5t10.symm]; subst hx₅; wram_simp)
    (by subst hx₆; wram_simp)
    (by rw [hf₆]; exact ColoredGraphAt.frame hΔ₀ h6m (by omega))
    (fun i hi => by rw [hx₆m, hy₁m _ (by omega), hx₅m]; exact htab i hi)
    (by rw [hf₆, hLlen]; omega) (by omega)
    (fun u => by
      rw [List.getElem?_eq_getElem (by omega), colorList_getElem_right u.2])
    (by rw [hf₆]; exact hF _ (by omega))) with y₂ ⟨hy₂f, hy₂f', hy₂m, hy₂r, hy₂v⟩
  rw [hf₆] at hy₂f hy₂f' hy₂m
  have hk₂ : ∀ j : Fin R, j ∈ [inA, inB, beta, half, one, zero, t15] →
      y₂.regs j = x₆.regs j := by
    intro j hj
    have hne : 16 ≤ j.val ∧ j ∉ gWG := by revert j; decide
    exact hy₂r j hne.1 hne.2
  have hy₂pa : y₂.regs inA = pa := by rw [hk₂ inA (by decide)]; subst hx₆; wram_simp [h1pa]
  have hy₂pb : y₂.regs inB = pb := by rw [hk₂ inB (by decide)]; subst hx₆; wram_simp [h1pb]
  have hy₂b : y₂.regs beta = radix w := by
    rw [hk₂ beta (by decide)]
    subst hx₆
    wram_simp [hk₁ beta (by decide), hk₄ beta (by decide)]
    exact hg₁.1
  have hy₂h : y₂.regs half = x.regs half := by
    rw [hk₂ half (by decide)]
    subst hx₆
    wram_simp [hk₁ half (by decide), hk₄ half (by decide)]
    subst hx₁
    wram_simp
  have hy₂o : y₂.regs one = 1 := by
    rw [hk₂ one (by decide)]
    subst hx₆
    wram_simp [hk₁ one (by decide), hk₄ one (by decide)]
    exact hg₁.2.1
  have hy₂z : y₂.regs zero = 0 := by
    rw [hk₂ zero (by decide)]
    subst hx₆
    wram_simp [hk₁ zero (by decide), h4z]
  have hy₂15 : y₂.regs t15 = y₁.regs t7 := by rw [hk₂ t15 (by decide)]; subst hx₆; wram_simp
  obtain ⟨g, hg⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
  rw [hg] at hy₂f hy₂f' hy₂v
  have hPΓ : ValAt w y₂.mem g (.prod .nat Ty.str) (Γ.n, Bab16.babStr Γ (Bab16.colorKey Γ Δ))
      (y₁.regs t7) :=
    ValAt.mono (fun q hq => by rw [hy₂m q hq, hx₆m]) hy₂f _ _ _ hy₁v
  wram_exec [hg, hy₂o, hy₂z, hy₂15, hF]
  refine ⟨⟨by wram_simp [hy₂b], by wram_simp [hy₂o], by wram_simp [hy₂z], by wfin⟩,
    by wfin, by wfin, fun q hq => ?_, fun j hj => ?_, ?_⟩
  · wram_simp
    rw [hy₂m q (by omega), hx₆m, hy₁m q (by omega), hx₅m, h4m q hq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · wram_simp [hy₂pa, hpa]
    · wram_simp [hy₂pb, hpb]
    · wram_simp [hy₂b, hb]
    · wram_simp [hy₂h]
  · wram_simp
    refine ⟨by omega, by omega, ?_, ?_⟩
    · upd_rd
      refine ⟨by omega, ?_, ?_⟩
      · upd_rd
        exact ValAt.mono (fun q hq => by upd_lt) (by omega) _ _ _ hPΓ
      · upd_rd
        exact ValAt.mono (fun q hq => by upd_lt) (by omega) _ _ _ hy₂v
    · show _ = 0
      upd_rd

end ShortestVectorLIP.WordRAM.Bab16
