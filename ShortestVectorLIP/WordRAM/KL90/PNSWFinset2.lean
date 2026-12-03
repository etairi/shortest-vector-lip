import ShortestVectorLIP.WordRAM.KL90.PNSWFinset

/-!
# [KL90] stage W4 on the word RAM: sets of pairs as points of an action

Step 4 of Luks's simplicity test (`Algorithm/KL90/PNSRound.lean`) runs TEST_ACTION on the orbit of
a directed cycle `O_z`, a set of edges `Finset (Fin k × Fin k)`, with the pointwise action (`open
Pointwise`, the permutations acting on pairs coordinatewise) and equality. This file gives the
memory representation (a characteristic vector in row-major order) and the word-RAM codes of the
action and of equality, as PairStabilizer's `PtRep`, `ActCode`, `EqvCode`. No result of the paper
is proved here.

## Representation

* `finsetPairRep`: a set `s : Finset (Fin N × Fin N)` at `p` is the cell `p` holding `N` and the
  cells `p + 1 + (a N + b)` holding `[(a, b) ∈ s]` (`1` or `0`).

## Level F

* `mem_perm_smul_finsetPair_iff`: `(a, b) ∈ g • s ↔ (g⁻¹ a, g⁻¹ b) ∈ s`;
  `pairIdx_lt`, `pairIdx_div`, `pairIdx_mod`, `pairIdx_inj` (row-major indices).

## Programs

* `finsetPairEqCode : EqvCode finsetPairRep unitCtxRep (fun _ => eqRel)` (`VecEqW` on `N²` cells,
  after one multiplication).
* `FinsetPairActW` (16 registers): the image `g • s` by the scatter
  `out[g a · N + g b] = in[a N + b]` over the flattened index `i < N²` (`a = i / N`, `b = i % N`);
  `finsetPairActCode : ActCode finsetPairRep (fun g s => g • s)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW
open scoped Pointwise

/-! ### Level F -/

/-- Membership in the image of a set of pairs under a permutation (coordinatewise action). -/
theorem mem_perm_smul_finsetPair_iff {N : ℕ} (g : Equiv.Perm (Fin N))
    (s : Finset (Fin N × Fin N)) (a b : Fin N) : (a, b) ∈ g • s ↔ (g.symm a, g.symm b) ∈ s := by
  conv_lhs => rw [show (a, b) = g • (g.symm a, g.symm b) by
    simp [Prod.smul_mk, Equiv.Perm.smul_def]]
  exact Finset.smul_mem_smul_finset_iff g

/-- A row-major index is below `N²`. -/
theorem pairIdx_lt {N a b : ℕ} (ha : a < N) (hb : b < N) : a * N + b < N * N := by
  have h2 : (a + 1) * N ≤ N * N := Nat.mul_le_mul_right N ha
  rw [Nat.succ_mul] at h2
  omega

/-- The row of a row-major index. -/
theorem pairIdx_div {N a b : ℕ} (hb : b < N) : (a * N + b) / N = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]

/-- The column of a row-major index. -/
theorem pairIdx_mod {N a b : ℕ} (hb : b < N) : (a * N + b) % N = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Row-major indices are injective. -/
theorem pairIdx_inj {N a b a' b' : ℕ} (hb : b < N) (hb' : b' < N) (h : a * N + b = a' * N + b') :
    a = a' ∧ b = b' := by
  refine ⟨?_, ?_⟩
  · rw [← pairIdx_div (a := a) hb, ← pairIdx_div (a := a') hb', h]
  · rw [← pairIdx_mod (a := a) hb, ← pairIdx_mod (a := a') hb', h]

/-- An index below `N²` is the row-major index of its row and column. -/
theorem pairIdx_div_mod (N j : ℕ) : j / N * N + j % N = j := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod j N

/-! ### Representation -/

/-- **Sets of pairs**: the cell `p` holds `N`, the cell `p + 1 + (a N + b)` holds `[(a, b) ∈ s]`. -/
def finsetPairRep : PtRep (fun N => Finset (Fin N × Fin N)) where
  At {N} _ m p s f := p + 1 + N * N ≤ f ∧ m p = N ∧
    ∀ a b : Fin N, m (p + 1 + ((a : ℕ) * N + b)) = if (a, b) ∈ s then 1 else 0
  mono_mem {N} _ _ _ _ _ _ h hm := ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.1,
    fun a b => by
      rw [hm _ (by have := h.1; have := pairIdx_lt a.2 b.2; omega)]; exact h.2.2 a b⟩
  mono h hf := ⟨h.1.trans hf, h.2⟩
  size _ := 0

/-! ### Equality of sets of pairs -/

namespace FinsetPairEqCW

/-- The registers of `VecEqW` in the code: `len` at `17`, the others at their own index. -/
def fb (j : Fin 12) : Fin 18 := if j.val = 2 then 17 else ⟨j.val, by have := j.2; omega⟩

theorem fb_injective : fb.Injective := by
  intro a b e
  unfold fb at e
  split_ifs at e with h1 h2 h2
  · exact Fin.ext (by omega)
  · have := congrArg Fin.val e; simp at this; have := b.2; omega
  · have := congrArg Fin.val e; simp at this; have := a.2; omega
  · exact Fin.ext (by simpa using congrArg Fin.val e)

theorem fb_ne (j : Fin 12) (q : Fin 18) (hq : 12 ≤ q.val) (hq' : q.val ≠ 17) : fb j ≠ q := by
  intro e
  unfold fb at e
  split_ifs at e
  · subst e; simp at hq'
  · have := congrArg Fin.val e; simp at this; have := j.2; omega

/-- The context register (unused). -/
abbrev pc : Fin 18 := 12
/-- The degree `N`. -/
abbrev nn : Fin 18 := 13
/-- `radix w` (unused). -/
abbrev beta : Fin 18 := 14
/-- `w / 2` (unused). -/
abbrev half : Fin 18 := 15
/-- The frontier (unchanged). -/
abbrev frontier : Fin 18 := 16
/-- The length `N²` of the vectors. -/
abbrev ln : Fin 18 := 17

/-- `N²`, then `VecEqW`. -/
def program : Code .standard 18 := ram[ ln ← nn * nn; ⟪VecEqW.program.rename fb⟫ ]

end FinsetPairEqCW

/-- **Equality of sets of pairs** (`KL90.eqRel`, by `VecEqW` on `N²` cells) as an `EqvCode`. -/
def finsetPairEqCode : EqvCode finsetPairRep unitCtxRep (fun _ => KL90.eqRel) where
  r := 18
  code := FinsetPairEqCW.program
  pc := FinsetPairEqCW.pc
  pa := FinsetPairEqCW.fb VecEqW.pa
  pb := FinsetPairEqCW.fb VecEqW.pb
  nn := FinsetPairEqCW.nn
  beta := FinsetPairEqCW.beta
  half := FinsetPairEqCW.half
  frontier := FinsetPairEqCW.frontier
  flag := FinsetPairEqCW.fb VecEqW.flag
  roles_nodup := by decide
  time N _ _ := VecEqW.time (N * N) + 1
  exec {w} x {N f c a b} _ _ _ hnn hf _ ha hb hfit := by
    have hNN : Fits w (N * N) := hfit.of_le (by have := ha.1; omega)
    unfold CitedRun FinsetPairEqCW.program
    wram_exec [hnn]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
    have k₁ : ∀ q : Fin 18, q ≠ FinsetPairEqCW.ln → y₁.regs q = x.regs q := by
      intro q hq; subst hy₁; wram_simp
    obtain ⟨y, hy, hflag, hmem, hpa, hpb, hlen, hframe⟩ :=
      VecEqW.exec_rename FinsetPairEqCW.fb FinsetPairEqCW.fb_injective y₁ (L := N * N) rfl rfl
        (show y₁.regs (FinsetPairEqCW.fb VecEqW.len) = N * N by subst hy₁; wram_simp [hnn])
        (hfit.of_le (by have := ha.1; rw [k₁ _ (by decide)]; omega))
        (hfit.of_le (by have := hb.1; rw [k₁ _ (by decide)]; omega))
    refine WP.of_execWithin hy ?_
    have hfr : y.regs FinsetPairEqCW.frontier = f := by
      rw [hframe _ fun j => FinsetPairEqCW.fb_ne j _ (by decide) (by decide), k₁ _ (by decide)]
      exact hf
    refine ⟨by omega, ?_, by rw [hfr], by rw [hfr]; omega, fun a' _ => by rw [hmem, em₁],
      fun r hr => ?_⟩
    · show y.regs (FinsetPairEqCW.fb VecEqW.flag) = (KL90.eqRel a b).toNat
      rw [hflag, em₁, k₁ _ (by decide), k₁ _ (by decide)]
      have hiff : (∀ k < N * N, x.mem (x.regs (FinsetPairEqCW.fb VecEqW.pa) + 1 + k) =
          x.mem (x.regs (FinsetPairEqCW.fb VecEqW.pb) + 1 + k)) ↔ a = b := by
        constructor
        · intro h
          ext ⟨u, v⟩
          have e := h _ (pairIdx_lt u.2 v.2)
          rw [ha.2.2 u v, hb.2.2 u v] at e
          by_cases h1 : (u, v) ∈ a <;> by_cases h2 : (u, v) ∈ b <;> simp_all
        · rintro rfl k hk
          have hNpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
          have hq : k / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
          have hr : k % N < N := Nat.mod_lt _ hNpos
          have h1 := ha.2.2 ⟨k / N, hq⟩ ⟨k % N, hr⟩
          have h2 := hb.2.2 ⟨k / N, hq⟩ ⟨k % N, hr⟩
          simp only [pairIdx_div_mod] at h1 h2
          rw [h1, h2]
      by_cases hab : a = b
      · rw [ite_eq_left (hiff.2 hab)]; simp [KL90.eqRel, hab]
      · rw [ite_eq_right (fun h => hab (hiff.1 h))]; simp [KL90.eqRel, hab]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hframe _ fun j => FinsetPairEqCW.fb_ne j _ (by decide) (by decide), k₁ _ (by decide)]
      · rw [hpa, k₁ _ (by decide)]
      · rw [hpb, k₁ _ (by decide)]
      · rw [hframe _ fun j => FinsetPairEqCW.fb_ne j _ (by decide) (by decide), k₁ _ (by decide)]
      · rw [hframe _ fun j => FinsetPairEqCW.fb_ne j _ (by decide) (by decide), k₁ _ (by decide)]
      · rw [hframe _ fun j => FinsetPairEqCW.fb_ne j _ (by decide) (by decide), k₁ _ (by decide)]

/-! ### The action on sets of pairs -/

namespace FinsetPairActW

/-- Input: the permutation `g` (`PermAt`). -/
abbrev pg : Fin 16 := 0
/-- Input: the set `s`. -/
abbrev px : Fin 16 := 1
/-- Input: the degree `N`. -/
abbrev nn : Fin 16 := 2
/-- `radix w` (unused). -/
abbrev beta : Fin 16 := 3
/-- `w / 2` (unused). -/
abbrev half : Fin 16 := 4
/-- The frontier. -/
abbrev frontier : Fin 16 := 5
/-- Output: the set `g • s`. -/
abbrev res : Fin 16 := 6
/-- Loop index (flattened). -/
abbrev i : Fin 16 := 7
/-- Scratch. -/
abbrev t : Fin 16 := 8
/-- Address scratch. -/
abbrev ad : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- The entry `[(a, b) ∈ s]`. -/
abbrev u : Fin 16 := 11
/-- The row `a`. -/
abbrev a : Fin 16 := 12
/-- The column `b`. -/
abbrev b : Fin 16 := 13
/-- `N²`. -/
abbrev nsq : Fin 16 := 14
/-- The target index `g a · N + g b`. -/
abbrev ga : Fin 16 := 15

/-- `out[g a · N + g b] = in[a N + b]` for `i = a N + b`. -/
def body : Code .standard 16 := ram[
  ad ← px + one; ad ← ad + i; u ← *ad; a ← i / nn; b ← i % nn;
  t ← pg + one; t ← t + a; ga ← *t; t ← pg + one; t ← t + b; t ← *t;
  ga ← ga * nn; ga ← ga + t; ad ← res + one; ad ← ad + ga; *ad ← u; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 16 := .loop (.lt i nsq) body

/-- **The image of a set of pairs** at the frontier: the header `N`, the scatter, the frontier
after the `N² + 1` cells. -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; *res ← nn; nsq ← nn * nn; i ← #0; ⟪loop⟫; ad ← res + one;
  frontier ← ad + nsq ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := N * N * 19 + 9

private def Inv {N : ℕ} (g : Equiv.Perm (Fin N)) (PG PX f : ℕ) (m : ℕ → ℕ) (j : ℕ)
    (y : Data 16) : Prop :=
  y.regs pg = PG ∧ y.regs px = PX ∧ y.regs nn = N ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs frontier = f ∧ y.regs nsq = N * N ∧ (∀ c < f, y.mem c = m c) ∧ y.mem f = N ∧
    ∀ a b : Fin N, (a : ℕ) * N + b < j →
      y.mem (f + 1 + ((g a : ℕ) * N + g b)) = m (PX + 1 + ((a : ℕ) * N + b))

private theorem body_step {w N PG PX f : ℕ} {g : Equiv.Perm (Fin N)} {m : ℕ → ℕ}
    (hg : PermAt w m PG g f) (hpx : PX + 1 + N * N ≤ f) (hfit : Fits w (f + 1 + N * N))
    (y : Data 16) (hy : Inv g PG PX f m (y.regs i) y) (hlt : y.regs i < N * N) :
    ∃ z, ExecWithin w body y z 17 ∧ Inv g PG PX f m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hPG, hPX, hN, hres, h1, hfr, hnsq, hlow, hhd, hk⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hk hlt ⊢
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  obtain ⟨a0, ha0⟩ : ∃ v, j / N = v := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ v, j % N = v := ⟨_, rfl⟩
  have ha0N : a0 < N := ha0 ▸ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  have hb0N : b0 < N := hb0 ▸ Nat.mod_lt _ hNpos
  have hjab : a0 * N + b0 = j := by rw [← ha0, ← hb0]; exact pairIdx_div_mod N j
  have hgf := hg.1
  obtain ⟨GA, hGA⟩ : ∃ v, (g ⟨a0, ha0N⟩ : ℕ) = v := ⟨_, rfl⟩
  obtain ⟨GB, hGB⟩ : ∃ v, (g ⟨b0, hb0N⟩ : ℕ) = v := ⟨_, rfl⟩
  have hGAN : GA < N := hGA ▸ (g _).2
  have hGBN : GB < N := hGB ▸ (g _).2
  have hga : y.mem (PG + 1 + a0) = GA := by
    rw [hlow _ (by omega), ← hGA]; exact hg.2.2 ⟨a0, ha0N⟩
  have hgb : y.mem (PG + 1 + b0) = GB := by
    rw [hlow _ (by omega), ← hGB]; exact hg.2.2 ⟨b0, hb0N⟩
  have hsj : y.mem (PX + 1 + j) = m (PX + 1 + j) := hlow _ (by omega)
  have hidx : GA * N + GB < N * N := pairIdx_lt hGAN hGBN
  have hGAm : GA * N ≤ N * N := by omega
  have f1 : Fits w (PX + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PX + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w a0 := hfit.of_le (by omega)
  have f4 : Fits w b0 := hfit.of_le (by omega)
  have f5 : Fits w (PG + 1) := hfit.of_le (by omega)
  have f6 : Fits w (PG + 1 + a0) := hfit.of_le (by omega)
  have f7 : Fits w (PG + 1 + b0) := hfit.of_le (by omega)
  have f8 : Fits w (GA * N) := hfit.of_le (by omega)
  have f9 : Fits w (GA * N + GB) := hfit.of_le (by omega)
  have f10 : Fits w (f + 1) := hfit.of_le (by omega)
  have f11 : Fits w (f + 1 + (GA * N + GB)) := hfit.of_le (by omega)
  have f12 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hPG, hPX, h1, hres, hj, hN, ha0, hb0, hga, hgb, hsj]
  refine ⟨⟨by wram_simp [hPG], by wram_simp [hPX], by wram_simp [hN], by wram_simp [hres],
    by wram_simp [h1], by wram_simp [hfr], by wram_simp [hnsq], fun c hc => ?_, ?_,
    fun a b hab => ?_⟩, by wram_simp⟩
  · have : c ≠ f + 1 + (GA * N + GB) := by omega
    wram_simp; exact hlow c hc
  · have : f ≠ f + 1 + (GA * N + GB) := by omega
    wram_simp; exact hhd
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hab | hab
    · have hne : f + 1 + ((g a : ℕ) * N + g b) ≠ f + 1 + (GA * N + GB) := by
        intro e
        obtain ⟨e1, e2⟩ := pairIdx_inj (g b).2 hGBN (by omega : (g a : ℕ) * N + g b = GA * N + GB)
        have ea : a = ⟨a0, ha0N⟩ := g.injective (Fin.ext (by rw [e1, hGA]))
        have eb : b = ⟨b0, hb0N⟩ := g.injective (Fin.ext (by rw [e2, hGB]))
        subst ea; subst eb
        simp only at hab
        omega
      wram_simp [hne]
      exact hk a b hab
    · obtain ⟨e1, e2⟩ := pairIdx_inj b.2 hb0N (hab.trans hjab.symm)
      have ea : a = ⟨a0, ha0N⟩ := Fin.ext e1
      have eb : b = ⟨b0, hb0N⟩ := Fin.ext e2
      subst ea; subst eb
      simp only [hGA, hGB]
      rw [hjab]
      wram_simp [hsj]

/-- **The image of a set of pairs.** -/
theorem exec {w : ℕ} (x : Data 16) {N f : ℕ} {g : Equiv.Perm (Fin N)}
    {s : Finset (Fin N × Fin N)} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hg : PermAt w x.mem (x.regs pg) g f) (hs : finsetPairRep.At w x.mem (x.regs px) s f)
    (hfit : Fits w (f + 1 + N * N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      finsetPairRep.At w y.mem f (g • s) (y.regs frontier) ∧ y.regs frontier = f + 1 + N * N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pg = x.regs pg ∧ y.regs px = x.regs px ∧
      y.regs nn = N ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨hsf, -, hse⟩ := hs
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fN : Fits w (N * N) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hn]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv g (x.regs pg) (x.regs px) f x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hn], by wram_simp [hf], by wram_simp,
      by wram_simp [hf], by wram_simp [hn], fun c hc => ?_, by wram_simp [hf, hn],
      fun a b hab => absurd hab (by omega)⟩
    have : c ≠ f := by omega
    wram_simp [hf]
  obtain ⟨z, hz, ⟨hzg, hzx, hzn, hzr, hz1, hzf, hzsq, hzlow, hzhd, hzk⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nsq) (body := body)
      (Inv g (x.regs pg) (x.regs px) f x.mem) (fun y hy => hy.2.2.2.2.2.2.1)
      (body_step hg (by omega) hfit) (by omega) hP
  have hzb : z.regs beta = y.regs beta := hz.regs_eq (by decide)
  have hzh : z.regs half = y.regs half := hz.regs_eq (by decide)
  rw [hyi] at hz
  refine WP.of_execWithin hz ?_
  wram_exec [hzr, hz1, hzsq]
  refine ⟨by wram_simp [hzr], ⟨by wram_simp; omega, by wram_simp [hzhd], fun a b => ?_⟩,
    by wram_simp, fun c hc => by wram_simp; exact hzlow c hc, by wram_simp [hzg],
    by wram_simp [hzx], by wram_simp [hzn], ?_, ?_⟩
  · wram_simp
    have e := hzk (g.symm a) (g.symm b) (pairIdx_lt (g.symm a).2 (g.symm b).2)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
    rw [e, hse (g.symm a) (g.symm b)]
    by_cases ht : (g.symm a, g.symm b) ∈ s
    · rw [ite_eq_left ht, ite_eq_left ((mem_perm_smul_finsetPair_iff g s a b).2 ht)]
    · rw [ite_eq_right ht,
        ite_eq_right (fun h => ht ((mem_perm_smul_finsetPair_iff g s a b).1 h))]
  · wram_simp [hzb]; subst hy; wram_simp
  · wram_simp [hzh]; subst hy; wram_simp

end FinsetPairActW

/-- **The action on sets of pairs** (`g • s`) as an `ActCode`. -/
def finsetPairActCode : ActCode finsetPairRep (fun g s => g • s) where
  r := 16
  code := FinsetPairActW.program
  pg := FinsetPairActW.pg
  px := FinsetPairActW.px
  nn := FinsetPairActW.nn
  beta := FinsetPairActW.beta
  half := FinsetPairActW.half
  frontier := FinsetPairActW.frontier
  res := FinsetPairActW.res
  roles_nodup := by decide
  time N _ := FinsetPairActW.time N
  size_act _ _ := rfl
  exec {w} x {N f g s} _ _ _ hnn hf hg hs hfit := by
    obtain ⟨y, hy, hres, hout, hfr, hmem, hpg, hpx, hn, hb, hh⟩ :=
      FinsetPairActW.exec x hf hnn hg hs (hfit.of_le (by unfold FinsetPairActW.time; omega))
    refine ⟨y, hy, by
      show finsetPairRep.At w y.mem (y.regs FinsetPairActW.res) (g • s) _
      rw [hres]; exact hout, by omega, by unfold FinsetPairActW.time at *; omega, hmem,
      fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpg
    · exact hpx
    · exact hn.trans hnn.symm
    · exact hb
    · exact hh

end ShortestVectorLIP.WordRAM.KL90W
