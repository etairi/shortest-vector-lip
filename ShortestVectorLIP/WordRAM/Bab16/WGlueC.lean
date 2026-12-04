import ShortestVectorLIP.WordRAM.Bab16.WGlueB
import ShortestVectorLIP.WordRAM.Bab16.AMBab
import ShortestVectorLIP.WordRAM.OracleContracts

/-!
# [Bab16], route A, stage 2: one graph as a colored string

The conversion of one vertex-colored graph `G` at `p` (`WordRAM.ColoredGraphAt`: `n`, the `n²`
adjacency bits, the `n` colors) into the pair `(n, babStr G (colorKey Γ Δ))` of the abstract
machine's input (`Bab16.babInput`, `docs/notes/Bab16-color-handoff.md`): reserve the array cell
`[n + n², →e₀, …]`, store the color keys (`gKeys`), then the adjacency bits in the order
`u n + v` (`gAdj`), then a block of `n` and the pair cell (`graphC_spec`). It runs within
`n (8 |L| + 58) + 50 n² + 62` instructions for a color table `L`. No numbered lemma of the paper
corresponds to this file; it serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### The adjacency bits -/

/-- Bit `t3` of the graph at `t11`, as a block whose pointer is stored in the cell
`t2 + 1 + t0 + t3`. -/
def gAdjBody : Code .standard R := ram[
  t13 ← t11 + one; t13 ← t13 + t3; t9 ← *t13; ⟪ofWordC⟫;
  t13 ← t2 + one; t13 ← t13 + t0; t13 ← t13 + t3; *t13 ← t8; t3 ← t3 + one ]

/-- The `t1` adjacency bits. -/
def gAdj : Code .standard R := .seq ram[ t3 ← zero ] (.loop (.lt t3 t1) gAdjBody)

/-- The invariant of `gAdj` after `k` bits: the keys stay, and `k` bits are stored. -/
def AdjBitInv (w A n lo lo₀ p : ℕ) (vk : ℕ → ℕ) (x : Data R) (k : ℕ) (y : Data R) : Prop :=
  y.regs t3 = k ∧ lo₀ ≤ y.regs frontier ∧ y.regs frontier ≤ lo₀ + 4 * k ∧
    (∀ q ≤ A, y.mem q = x.mem q) ∧ BlocksAt w y.mem (A + 1) lo n vk (y.regs frontier) ∧
    BlocksAt w y.mem (A + 1 + n) lo₀ k (fun i => x.mem (p + 1 + i)) (y.regs frontier) ∧
    ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y.regs j = x.regs j

theorem gAdjBody_step {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {n M A p lo lo₀ : ℕ}
    {vk : ℕ → ℕ} (h0 : x.regs t0 = n) (h1 : x.regs t1 = M) (h2 : x.regs t2 = A)
    (h11 : x.regs t11 = p) (hAlo : A + 1 + n + M ≤ lo) (hlo : lo ≤ lo₀) (hp : p + 1 + M ≤ A)
    (hbits : ∀ i < M, x.mem (p + 1 + i) ≤ 1) (hfit : Fits w (lo₀ + 4 * M)) {k : ℕ} (hk : k < M)
    {y : Data R} (hy : AdjBitInv w A n lo lo₀ p vk x k y) :
    (Cond.lt t3 t1).Holds y ∧ ∃ z, ExecWithin w gAdjBody y z 48 ∧
      AdjBitInv w A n lo lo₀ p vk x (k + 1) z := by
  obtain ⟨hy3, hyf, hyf', hym, hyk, hyb, hyr⟩ := hy
  obtain ⟨hb, ho, hz, -⟩ := hg
  have hy1 : y.regs t1 = M := by rw [hyr t1 (by decide) (by decide), h1]
  have hy0 : y.regs t0 = n := by rw [hyr t0 (by decide) (by decide), h0]
  have hy2 : y.regs t2 = A := by rw [hyr t2 (by decide) (by decide), h2]
  have hy11 : y.regs t11 = p := by rw [hyr t11 (by decide) (by decide), h11]
  have hyo : y.regs one = 1 := by rw [hyr one (by decide) (by decide), ho]
  have hyz : y.regs zero = 0 := by rw [hyr zero (by decide) (by decide), hz]
  have hyb' : y.regs beta = radix w := by rw [hyr beta (by decide) (by decide), hb]
  refine ⟨by rw [Cond.holds_lt, hy3, hy1]; exact hk, ?_⟩
  obtain ⟨g, hg'⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hg'] at hyf hyf' hyk hyb
  have hbit : y.mem (p + 1 + k) = x.mem (p + 1 + k) := hym _ (by omega)
  have hfp1 : Fits w (p + 1) := hfit.of_le (by omega)
  have hfp2 : Fits w (p + 1 + k) := hfit.of_le (by omega)
  have hfA1 : Fits w (A + 1) := hfit.of_le (by omega)
  have hfA2 : Fits w (A + 1 + n) := hfit.of_le (by omega)
  have hfA3 : Fits w (A + 1 + n + k) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold gAdjBody
  wram_exec [hy11, hyo, hy3, hbit]
  refine WP.name fun y₃ hy₃ => ?_
  have hr₃ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y₃.regs j = y.regs j := by
    intro j hj hjW
    have := ne_of_not_mem_gW hjW (k := t9)
    have := ne_of_not_mem_gW hjW (k := t13)
    subst hy₃
    wram_simp
  have hf₃ : y₃.regs frontier = g := by subst hy₃; wram_simp [hg']
  have hm₃ : y₃.mem = y.mem := by subst hy₃; rfl
  have hg₃ : Glob w y₃ := ⟨by rw [hr₃ beta (by decide) (by decide), hyb'],
    by rw [hr₃ one (by decide) (by decide), hyo], by rw [hr₃ zero (by decide) (by decide), hyz],
    by rw [hf₃]; omega⟩
  wram_call (ofWordC_spec hw hg₃ (v := x.mem (p + 1 + k)) (by subst hy₃; wram_simp)
    (hfit.of_le (by have := hbits k hk; omega)) (by rw [hf₃]; exact hfit.of_le (by omega)))
    with y₄ ⟨h8, hnat, hlt, hle, hmem, hout⟩
  rw [hf₃] at h8 hnat hlt hle hmem
  have hr₄ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y₄.regs j = x.regs j := fun j hj hjW => by
    rw [hout j hj (ne_of_not_mem_gW hjW) (ne_of_not_mem_gW hjW), hr₃ j hj hjW, hyr j hj hjW]
  have h42 : y₄.regs t2 = A := by rw [hr₄ t2 (by decide) (by decide), h2]
  have h40 : y₄.regs t0 = n := by rw [hr₄ t0 (by decide) (by decide), h0]
  have h4o : y₄.regs one = 1 := by rw [hr₄ one (by decide) (by decide), ho]
  have h43 : y₄.regs t3 = k := by
    rw [hout t3 (by decide) (by decide) (by decide)]
    subst hy₃
    wram_simp [hy3]
  wram_exec [h42, h40, h4o, h43, h8]
  refine ⟨by wram_simp, by wram_simp; omega, by wram_simp; omega, fun q hq => ?_, ?_, ?_,
    fun j hj hjW => ?_⟩
  · have hq' : A + 1 + n + k ≠ q := by omega
    wram_simp
    rw [hmem q (by omega), hm₃, hym q hq]
  · wram_simp
    refine hyk.frame (fun u hu => ?_) (fun a ha1 ha2 => ?_) hlt.le
    · rw [Function.update_of_ne (by omega), hmem _ (by omega), hm₃]
    · rw [Function.update_of_ne (by omega), hmem a ha2, hm₃]
  · wram_simp
    refine BlocksAt.snoc (hyb.frame (fun u hu => ?_) (fun a ha1 ha2 => ?_) hlt.le) ?_ ?_
    · rw [Function.update_of_ne (by omega), hmem _ (by omega), hm₃]
    · rw [Function.update_of_ne (by omega), hmem a ha2, hm₃]
    · rw [Function.update_self]
      omega
    · rw [Function.update_self]
      exact ⟨Holds.of_eqOn hnat.1 fun a ha1 _ => Function.update_of_ne (by omega) _ _, hnat.2⟩
  · have := ne_of_not_mem_gW hjW (k := t13)
    have := ne_of_not_mem_gW hjW (k := t3)
    wram_simp [hr₄ j hj hjW]

/-- **The adjacency bits.** From `x` with `n` in `t0`, `M` in `t1`, the array cell `A` in `t2` and
the graph at `p` (register `t11`), `gAdj` stores in the cells `A + 1 + n + i`, `i < M`, pointers to
blocks of the bits at `p + 1 + i`, within `50 M + 3` instructions, keeping `n` key cells. -/
theorem gAdj_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {n M A p lo lo₀ : ℕ}
    {vk : ℕ → ℕ} (h0 : x.regs t0 = n) (h1 : x.regs t1 = M) (h2 : x.regs t2 = A)
    (h11 : x.regs t11 = p) (hf : x.regs frontier = lo₀) (hAlo : A + 1 + n + M ≤ lo)
    (hlo : lo ≤ lo₀) (hp : p + 1 + M ≤ A) (hbits : ∀ i < M, x.mem (p + 1 + i) ≤ 1)
    (hk : BlocksAt w x.mem (A + 1) lo n vk lo₀) (hfit : Fits w (lo₀ + 4 * M)) :
    ∃ y, ExecWithin w gAdj x y (50 * M + 3) ∧ AdjBitInv w A n lo lo₀ p vk x M y := by
  have h₀ : ExecWithin w (ram[ t3 ← zero ] : Code .standard R) x (x.set t3 (x.regs zero)) 1 :=
    ExecWithin.copy
  rw [hg.2.2.1] at h₀
  have hI₀ : AdjBitInv w A n lo lo₀ p vk x 0 (x.set t3 0) :=
    ⟨by wram_simp, by wfin [hf], by wfin [hf], fun q _ => rfl, by wram_simp [hf]; exact hk,
      BlocksAt.zero _ _ _ _ _ _, fun j _ hjW => by
        have := ne_of_not_mem_gW hjW (k := t3)
        wram_simp⟩
  obtain ⟨y, hy, hIy⟩ := loop_steps M 48 (AdjBitInv w A n lo lo₀ p vk x)
    (cond := .lt t3 t1) (body := gAdjBody)
    (fun y hy => by
      obtain ⟨hy3, -, -, -, -, -, hyr⟩ := hy
      rw [Cond.holds_lt, hy3, hyr t1 (by decide) (by decide), h1]
      exact Nat.lt_irrefl _)
    (fun k hk y hy => gAdjBody_step hw hg h0 h1 h2 h11 hAlo hlo hp hbits hfit hk hy) hI₀
  exact ⟨y, (h₀.seq hy).mono (by omega), hIy⟩

/-! ### One graph -/

/-- Read `n`, reserve the array cell `[n + n², …]` at the frontier (its address in `t2`). -/
def graphHead : Code .standard R := ram[
  t0 ← *t11; t1 ← t0 * t0; t2 ← frontier; t13 ← t0 + t1; *t2 ← t13; t13 ← t13 + one;
  t13 ← t2 + t13; frontier ← t13 ]

/-- A block of `n` and the pair cell `[→n, →array]` (its address in `t7`). -/
def graphTail : Code .standard R := ram[
  t9 ← t0; ⟪ofWordC⟫; t13 ← frontier; *t13 ← t8; t14 ← t13 + one; *t14 ← t2; t7 ← t13;
  frontier ← t14 + one ]

/-- **One graph** at `t11` as the pair `(n, colored string)`, with the color table at `t10` and
the offset of the graph's colors in `t12`. -/
def graphC : Code .standard R := .seq graphHead (.seq gKeys (.seq gAdj graphTail))

/-- The registers `graphC` writes. -/
def gWG : List (Fin R) := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t13, t14, frontier]

theorem gW_sub_gWG : ∀ j : Fin R, j ∈ gW → j ∈ gWG := by decide

/-- The instruction bound of `graphC` for a graph on `n` vertices and a color table of length
`N`. -/
def graphTime (N n : ℕ) : ℕ := n * (8 * N + 58) + 50 * (n * n) + 62

/-- An array of numbers from cells of pointers to blocks: the first `n` entries, then the rest. -/
theorem valAt_array_of_blocks {w : ℕ} {m : ℕ → ℕ} {f A lo lo₀ n : ℕ} {arr : Array ℕ}
    {vk vb : ℕ → ℕ} (hA : A + 1 + arr.size ≤ f) (hs : m A = arr.size) (hn : n ≤ arr.size)
    (hk : BlocksAt w m (A + 1) lo n vk f)
    (hb : BlocksAt w m (A + 1 + n) lo₀ (arr.size - n) vb f)
    (hvk : ∀ i < n, vk i = GraphIso.get arr i)
    (hvb : ∀ i < arr.size - n, vb i = GraphIso.get arr (n + i)) :
    ValAt w m f (.array .nat) arr A := by
  refine ⟨hA, hs, fun i hi => ?_⟩
  change NatAt w m (m (A + 1 + i)) arr[i] f
  rw [← GraphIso.get_eq_getElem hi]
  by_cases hin : i < n
  · rw [← hvk i hin]
    exact (hk i hin).2
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    rw [← hvb j (by omega), show A + 1 + (n + j) = A + 1 + n + j by omega]
    exact (hb j (by omega)).2

theorem graphTime_ge (N n : ℕ) : 50 * (n * n) + 58 * n + 62 ≤ graphTime N n := by
  unfold graphTime
  have : 58 * n ≤ n * (8 * N + 58) := by nlinarith
  omega

/-- **One graph as a colored string.** From the graph `G` at `p` (register `t11`), the color table
`L = colorList Γ Δ` at `C` (register `t10`) below the frontier, and the offset `off` (register
`t12`) of the colors of `G` in it, `graphC` leaves at `t7` the pair `(G.n, babStr G (colorKey Γ Δ))`
of the input of the abstract machine, within `graphTime (Γ.n + Δ.n) G.n` instructions, allocating
at the frontier only and writing only the registers of `gWG`. -/
theorem graphC_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x)
    {Γ Δ G : Algorithm.ColoredGraph} {p C off : ℕ} (h11 : x.regs t11 = p)
    (h10 : x.regs t10 = C) (h12 : x.regs t12 = off)
    (hG : ColoredGraphAt x.mem p G (x.regs frontier))
    (hl : ∀ (i : ℕ) (hi : i < (Bab16.colorList Γ Δ).length),
      x.mem (C + i) = (Bab16.colorList Γ Δ)[i])
    (hC : C + (Bab16.colorList Γ Δ).length ≤ x.regs frontier)
    (hoff : off + G.n ≤ (Bab16.colorList Γ Δ).length)
    (hcol : ∀ u : Fin G.n, (Bab16.colorList Γ Δ)[off + u]? = some (G.color u))
    (hfit : Fits w (x.regs frontier + graphTime (Γ.n + Δ.n) G.n)) :
    ∃ y, ExecWithin w graphC x y (graphTime (Γ.n + Δ.n) G.n) ∧
      x.regs frontier ≤ y.regs frontier ∧
      y.regs frontier ≤ x.regs frontier + graphTime (Γ.n + Δ.n) G.n ∧
      (∀ q < x.regs frontier, y.mem q = x.mem q) ∧
      (∀ j : Fin R, 16 ≤ j.val → j ∉ gWG → y.regs j = x.regs j) ∧
      ValAt w y.mem (y.regs frontier) (.prod .nat Ty.str)
        (G.n, Bab16.babStr G (Bab16.colorKey Γ Δ)) (y.regs t7) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hG hC hfit ⊢
  obtain ⟨hGf, hGn, hGadj, -⟩ := hG
  have hLlen : (Bab16.colorList Γ Δ).length = Γ.n + Δ.n := Bab16.length_colorList Γ Δ
  have hT := graphTime_ge (Γ.n + Δ.n) G.n
  have hF : ∀ v, v ≤ f + graphTime (Γ.n + Δ.n) G.n → Fits w v := fun v hv => hfit.of_le hv
  have hnn : Fits w (G.n * G.n) := hF _ (by omega)
  unfold graphC graphHead graphTail
  wram_exec [h11, hGn, hf, ho, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = Function.update x.mem f (G.n + G.n * G.n) := by subst hx₁; wram_simp
  have hx₁r : ∀ j : Fin R, 16 ≤ j.val → j ∉ gWG → x₁.regs j = x.regs j := by
    intro j _ hj
    have : j ≠ t0 := fun h => hj (h ▸ by decide)
    have : j ≠ t1 := fun h => hj (h ▸ by decide)
    have : j ≠ t2 := fun h => hj (h ▸ by decide)
    have : j ≠ t13 := fun h => hj (h ▸ by decide)
    have : j ≠ frontier := fun h => hj (h ▸ by decide)
    subst hx₁
    wram_simp
  have hg₁ : Glob w x₁ := by
    subst hx₁
    exact ⟨by wram_simp [hb], by wram_simp [ho], by wram_simp [hz], by wram_simp; omega⟩
  wram_call (gKeys_spec hw hg₁ (n := G.n) (A := f) (C := C) (off := off)
    (lo := f + (G.n + G.n * G.n + 1)) (L := Bab16.colorList Γ Δ) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [h10]) (by subst hx₁; wram_simp [h12])
    (by subst hx₁; wram_simp) (by omega)
    (fun i hi => by rw [hx₁m, Function.update_of_ne (by omega), hl]) (by omega) hoff
    (hF _ (by omega))) with y₂ ⟨h23, h2f, h2f', h2m, h2k, h2r⟩
  have hr₂ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gWG → y₂.regs j = x.regs j := fun j hj hjW => by
    rw [h2r j hj (fun h => hjW (gW_sub_gWG j h)), hx₁r j hj hjW]
  have hg₂ : Glob w y₂ := ⟨by rw [h2r beta (by decide) (by decide)]; exact hg₁.1,
    by rw [h2r one (by decide) (by decide)]; exact hg₁.2.1,
    by rw [h2r zero (by decide) (by decide)]; exact hg₁.2.2.1, by omega⟩
  have hx₁0 : x₁.regs t0 = G.n := by subst hx₁; wram_simp
  have hx₁1 : x₁.regs t1 = G.n * G.n := by subst hx₁; wram_simp
  have hx₁2 : x₁.regs t2 = f := by subst hx₁; wram_simp
  have hx₁11 : x₁.regs t11 = p := by subst hx₁; wram_simp [h11]
  have hbit : ∀ i < G.n * G.n, x.mem (p + 1 + i) ≤ 1 ∧ x.mem (p + 1 + i) = GraphIso.get
      (Bab16.babStr G (Bab16.colorKey Γ Δ)) (G.n + i) := by
    intro i hi
    have hn0 : 0 < G.n := by
      rcases Nat.eq_zero_or_pos G.n with h | h
      · rw [h] at hi; omega
      · exact h
    have hu : i / G.n < G.n := by
      rw [Nat.div_lt_iff_lt_mul hn0]
      exact hi
    have hv : i % G.n < G.n := Nat.mod_lt _ hn0
    have hi' : i / G.n * G.n + i % G.n = i := Nat.div_add_mod' i G.n
    have h1 : x.mem (p + 1 + (i / G.n * G.n + i % G.n)) =
        (G.adj ⟨i / G.n, hu⟩ ⟨i % G.n, hv⟩).toNat := hGadj ⟨i / G.n, hu⟩ ⟨i % G.n, hv⟩
    have h2 : GraphIso.get (Bab16.babStr G (Bab16.colorKey Γ Δ)) (G.n + (i / G.n * G.n + i % G.n))
        = (G.adj ⟨i / G.n, hu⟩ ⟨i % G.n, hv⟩).toNat :=
      Bab16.get_babStr_pair G (Bab16.colorKey Γ Δ) ⟨i / G.n, hu⟩ ⟨i % G.n, hv⟩
    rw [hi'] at h1 h2
    exact ⟨by rw [h1]; exact Bool.toNat_le _, by rw [h1, h2]⟩
  have h2mem : ∀ q ≤ f, y₂.mem q = x₁.mem q := h2m
  wram_exec
  wram_call (gAdj_spec hw hg₂ (n := G.n) (M := G.n * G.n) (A := f) (p := p)
    (lo := f + (G.n + G.n * G.n + 1)) (lo₀ := y₂.regs frontier)
    (vk := gKeyVal (Bab16.colorList Γ Δ) C off x₁)
    (by rw [h2r t0 (by decide) (by decide), hx₁0])
    (by rw [h2r t1 (by decide) (by decide), hx₁1])
    (by rw [h2r t2 (by decide) (by decide), hx₁2])
    (by rw [h2r t11 (by decide) (by decide), hx₁11]) rfl (by omega) h2f (by omega)
    (fun i hi => by
      rw [h2mem _ (by omega), hx₁m, Function.update_of_ne (by omega)]
      exact (hbit i hi).1)
    h2k (hF _ (by omega))) with y₃ ⟨h33, h3f, h3f', h3m, h3k, h3b, h3r⟩
  have hr₃ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gWG → y₃.regs j = x.regs j := fun j hj hjW => by
    rw [h3r j hj (fun h => hjW (gW_sub_gWG j h)), hr₂ j hj hjW]
  have h30 : y₃.regs t0 = G.n := by
    rw [h3r t0 (by decide) (by decide), h2r t0 (by decide) (by decide), hx₁0]
  have h32 : y₃.regs t2 = f := by
    rw [h3r t2 (by decide) (by decide), h2r t2 (by decide) (by decide), hx₁2]
  have hg₃ : Glob w y₃ := ⟨by rw [h3r beta (by decide) (by decide)]; exact hg₂.1,
    by rw [h3r one (by decide) (by decide)]; exact hg₂.2.1,
    by rw [h3r zero (by decide) (by decide)]; exact hg₂.2.2.1, by omega⟩
  wram_exec [h30]
  refine WP.name fun y₃' hy₃' => ?_
  have hf₃' : y₃'.regs frontier = y₃.regs frontier := by subst hy₃'; wram_simp
  have hg₃' : Glob w y₃' := by
    subst hy₃'
    exact ⟨by wram_simp [hg₃.1], by wram_simp [hg₃.2.1], by wram_simp [hg₃.2.2.1],
      by wram_simp; omega⟩
  wram_call (ofWordC_spec hw hg₃' (v := G.n) (by subst hy₃'; wram_simp [h30]) (hF _ (by omega))
    (by rw [hf₃']; exact hF _ (by omega))) with y₄ ⟨h8, hnat, hlt, hle, hmem, hout⟩
  rw [hf₃'] at h8 hnat hlt hle hmem
  have hm₃' : y₃'.mem = y₃.mem := by subst hy₃'; rfl
  have h42 : y₄.regs t2 = f := by
    rw [hout t2 (by decide) (by decide) (by decide)]
    subst hy₃'
    wram_simp [h32]
  have hr₄ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gWG → y₄.regs j = x.regs j := fun j hj hjW => by
    have : j ≠ t9 := fun h => hjW (h ▸ by decide)
    rw [hout j hj (fun h => hjW (h ▸ by decide)) (fun h => hjW (h ▸ by decide)), ← hr₃ j hj hjW]
    subst hy₃'
    wram_simp
  obtain ⟨g₄, hg₄⟩ : ∃ g, y₄.regs frontier = g := ⟨_, rfl⟩
  rw [hg₄] at hlt hle
  have hKT : G.n * (8 * (Bab16.colorList Γ Δ).length + 58) =
      G.n * (8 * (Γ.n + Δ.n) + 58) := by rw [hLlen]
  have h4o : y₄.regs one = 1 := by rw [hr₄ one (by decide) (by decide), ho]
  wram_exec [h42, h8, hg₄, hF, h4o]
  have hfm : ∀ q < y₃.regs frontier, Function.update (Function.update y₄.mem g₄
      (y₃.regs frontier)) (g₄ + 1) f q = y₃.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem q (by omega),
      hm₃']
  have hsz := Bab16.size_babStr G (Bab16.colorKey Γ Δ)
  refine ⟨by unfold graphTime; omega, by wfin, by wfin, fun q hq => ?_, fun j hj hjW => ?_, ?_⟩
  · wram_simp
    rw [hmem q (by omega), hm₃', h3m q (by omega), h2mem q (by omega), hx₁m,
      Function.update_of_ne (by omega)]
  · have : j ≠ t13 := fun h => hjW (h ▸ by decide)
    have : j ≠ t14 := fun h => hjW (h ▸ by decide)
    have : j ≠ t7 := fun h => hjW (h ▸ by decide)
    have : j ≠ frontier := fun h => hjW (h ▸ by decide)
    wram_simp [hr₄ j hj hjW]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · change NatAt w _ _ G.n _
      rw [Function.update_of_ne (by omega), Function.update_self]
      have hn2 := hnat.2
      rw [hg₄] at hn2
      exact ⟨Holds.of_eqOn hnat.1 fun a _ ha2 => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)], by omega⟩
    · change ValAt w _ _ (.array .nat) (Bab16.babStr G (Bab16.colorKey Γ Δ)) _
      rw [Function.update_self]
      refine valAt_array_of_blocks (lo := f + (G.n + G.n * G.n + 1)) (lo₀ := y₂.regs frontier)
        (n := G.n) (vk := gKeyVal (Bab16.colorList Γ Δ) C off x₁)
        (vb := fun i => y₂.mem (p + 1 + i)) (by omega) ?_ (by omega) ?_ ?_ (fun i hi => ?_)
        (fun i hi => ?_)
      · rw [hfm f (by omega), h3m f le_rfl, h2mem f le_rfl, hx₁m, Function.update_self, hsz]
      · exact h3k.frame (fun u _ => hfm _ (by omega)) (fun a _ ha2 => hfm a (by omega))
          (by omega)
      · rw [show (Bab16.babStr G (Bab16.colorKey Γ Δ)).size - G.n = G.n * G.n by omega]
        exact h3b.frame (fun u _ => hfm _ (by omega)) (fun a _ ha2 => hfm a (by omega))
          (by omega)
      · obtain ⟨hlt', he⟩ := List.getElem?_eq_some_iff.1 (hcol ⟨i, hi⟩)
        have he' : (Bab16.colorList Γ Δ)[off + i]'hlt' = G.color ⟨i, hi⟩ := he
        have hv : GraphIso.get (Bab16.babStr G (Bab16.colorKey Γ Δ)) i =
            Bab16.colorKey Γ Δ (G.color ⟨i, hi⟩) := Bab16.get_babStr_vertex G _ ⟨i, hi⟩
        rw [hv]
        unfold gKeyVal
        rw [hx₁m, Function.update_of_ne (by omega), hl (off + i) hlt', he']
        rfl
      · rw [h2mem _ (by omega), hx₁m, Function.update_of_ne (by omega)]
        exact (hbit i (by omega)).2

end ShortestVectorLIP.WordRAM.Bab16
