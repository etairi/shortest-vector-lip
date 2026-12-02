import ShortestVectorLIP.WordRAM.SW19.CoHyperObj

/-!
# [SW19, Lemma 12] on the word RAM: the relabeled hypergraph `(K, A)^π` (M9, W4)

The canonical forms of CL_Hyper serialize `relabelObj π (hyperEmb x)` (the keys of the bundles in
the case `1 < s < t`) and `relabelObj π (reqObj r)` (the branch loop). This file writes the first.
It proves no numbered statement of [SW19] or of the paper.

* `hyperEdgeRel π p`, `relabelObj_hyperEmb`: `(K, A)^π = (K.map edge^π, A^π)` with
  `edge^π (Δρ, S) = ((Δρ)^π, S^π)`.
* `HyperObjChainAt`: a chain of objects, most recent first (`[→X, →next]` cells).
* `HyperEmbW` (`24 + 36` registers; `HyperRelCosetW` and `HyperRelVSetW` share the bank `24 + j`):
  from an instance `x = [→K, →A]` (`HyperInstAt`) and `π` (`PermAt`): for every hyperedge the
  relabeled coset, the relabeled vertex set and the 4-cell tuple, chained; the set node of the
  edges (the chain reversed into its pointer cells); the relabeled focus; the outer tuple.
  `time N t g`, `alloc N t g` for `t = |K|` and `g` the total number of generators of the cosets
  of `K` (`hyperGens`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- A relabeled hyperedge `((Δρ)^π, S^π)`. -/
def hyperEdgeRel (π : Equiv.Perm (Fin N)) (p : LCoset N × Finset (Fin N)) : HFObj N :=
  .tuple [(hyperRelCoset π p.1).obj, CanonTransporter.relabelObj π (vsetObj p.2)]

theorem relabelObj_hyperEdge (π : Equiv.Perm (Fin N)) (p : LCoset N × Finset (Fin N)) :
    CanonTransporter.relabelObj π (hyperEdge p) = hyperEdgeRel π p := by
  rw [hyperEdge, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map]
  rfl

/-- **The relabeled hypergraph** `(K, A)^π`. -/
theorem relabelObj_hyperEmb (π : Equiv.Perm (Fin N)) (x : HyperInst N) :
    CanonTransporter.relabelObj π (hyperEmb x) =
      .tuple [.set (x.K.map (hyperEdgeRel π)), CanonTransporter.relabelObj π (vsetObj x.A)] := by
  rw [hyperEmb, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map, List.map_cons,
    List.map_cons, List.map_nil, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map,
    List.map_map]
  rfl

/-- The total number of generators of the cosets of a hypergraph. -/
def hyperGens (K : List (LCoset N × Finset (Fin N))) : ℕ :=
  (K.map fun p => p.1.2.length).sum

theorem length_le_hyperGens {K : List (LCoset N × Finset (Fin N))} {k : ℕ} (hk : k < K.length) :
    K[k].1.2.length ≤ hyperGens K := by
  unfold hyperGens
  have h : K[k].1.2.length ∈ K.map fun p => p.1.2.length :=
    List.mem_map.2 ⟨K[k], List.getElem_mem hk, rfl⟩
  exact List.le_sum_of_mem h

end LevelF

/-- Reading the cell just written. -/
theorem hyperUpd_eq {m : ℕ → ℕ} {a b : ℕ} (v : ℕ) (h : a = b) : Function.update m a v b = v := by
  subst h
  exact Function.update_self _ _ _

/-! ### Chains of objects -/

section Chain

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- Raising the bound keeps an object valid. -/
theorem hyperHFObjAt_mono {p f f' : ℕ} {X : HFObj N} (h : HFObjAt w m p X f) (hf : f ≤ f') :
    HFObjAt w m p X f' := by
  induction h with
  | vertex v hp htag hv => exact .vertex v (by omega) htag hv
  | coset ρ S hp htag hρ hS => exact .coset ρ S (by omega) htag (hρ.mono hf) (hS.mono hf)
  | tuple l hp htag hlen _ ih => exact .tuple l (by omega) htag hlen fun i hi => ih i hi hf
  | set l hp htag hlen _ ih => exact .set l (by omega) htag hlen fun i hi => ih i hi hf

/-- **A chain of objects** at `q`, most recent first: two-cell nodes `[→X, →next]`. -/
def HyperObjChainAt (w : ℕ) (m : ℕ → ℕ) {N : ℕ} : ℕ → List (HFObj N) → ℕ → Prop
  | _, [], _ => True
  | q, X :: rest, f => q + 1 < f ∧ HFObjAt w m (m q) X f ∧ HyperObjChainAt w m (m (q + 1)) rest f

theorem HyperObjChainAt.mono_mem {q f : ℕ} {l : List (HFObj N)} (h : HyperObjChainAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : HyperObjChainAt w m' q l f := by
  induction l generalizing q with
  | nil => trivial
  | cons X rest ih =>
    obtain ⟨hq, hX, hr⟩ := h
    refine ⟨hq, ?_, ?_⟩
    · rw [hm q (by omega)]
      exact hX.mono_mem hm
    · rw [hm (q + 1) hq]
      exact ih hr

theorem HyperObjChainAt.mono {q f f' : ℕ} {l : List (HFObj N)} (h : HyperObjChainAt w m q l f)
    (hf : f ≤ f') : HyperObjChainAt w m q l f' := by
  induction l generalizing q with
  | nil => trivial
  | cons X rest ih => exact ⟨by have := h.1; omega, hyperHFObjAt_mono h.2.1 hf, ih h.2.2⟩

/-- **The cells of a stored chain of objects.** -/
theorem HyperObjChainAt.cell :
    ∀ {q f : ℕ} {l : List (HFObj N)}, HyperObjChainAt w m q l f → ∀ j (hj : j < l.length),
      chainCell m q j + 1 < f ∧ HFObjAt w m (m (chainCell m q j)) l[j] f
  | _, _, [], _, j, hj => absurd hj (by simp)
  | _, _, _ :: _, h, 0, _ => ⟨h.1, h.2.1⟩
  | _, _, _ :: rest, h, j + 1, hj => by
    rw [chainCell_succ_eq]
    exact HyperObjChainAt.cell h.2.2 j (by simp at hj; omega)

end Chain

/-! ### `HyperEmbW` -/

namespace HyperEmbW

/-- Input: the instance record `[→K, →A]` (preserved). -/
abbrev px : Fin 60 := 0
/-- Input: `π` (preserved). -/
abbrev pp : Fin 60 := 1
/-- Constant one. -/
abbrev one : Fin 60 := 2
/-- Constant two. -/
abbrev two : Fin 60 := 3
/-- Constant three. -/
abbrev three : Fin 60 := 4
/-- `→K`. -/
abbrev pK : Fin 60 := 5
/-- `→A`. -/
abbrev pA : Fin 60 := 6
/-- `|K|`. -/
abbrev tK : Fin 60 := 7
/-- The frontier. -/
abbrev frontier : Fin 60 := 8
/-- Output: the outer tuple. -/
abbrev res : Fin 60 := 9
/-- The edge index. -/
abbrev kk : Fin 60 := 10
/-- The chain of the edge tuples. -/
abbrev chain : Fin 60 := 11
/-- The coset of the edge (then its relabeling). -/
abbrev c : Fin 60 := 12
/-- The vertex set of the edge (then its relabeling). -/
abbrev s : Fin 60 := 13
/-- Scratch. -/
abbrev t : Fin 60 := 14
/-- The edge tuple. -/
abbrev u : Fin 60 := 15
/-- The chain node. -/
abbrev nd : Fin 60 := 16
/-- The set node of the edges. -/
abbrev sk : Fin 60 := 17
/-- The pointer cursor (going down). -/
abbrev dst : Fin 60 := 18
/-- The chain cursor. -/
abbrev cur : Fin 60 := 19
/-- The reversal index. -/
abbrev ii : Fin 60 := 20
/-- The relabeled focus. -/
abbrev sa : Fin 60 := 21

/-- The bank of `HyperRelCosetW`: register `j` is register `24 + j`. -/
def bkC (j : Fin 36) : Fin 60 := ⟨24 + j.val, by have := j.2; omega⟩
/-- The bank of `HyperRelVSetW`: register `j` is register `24 + j`. -/
def bkV (j : Fin 20) : Fin 60 := ⟨24 + j.val, by have := j.2; omega⟩

theorem bkC_injective : bkC.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bkC] at this; exact Fin.ext (by omega)

theorem bkV_injective : bkV.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bkV] at this; exact Fin.ext (by omega)

theorem bkC_ne (j : Fin 36) (r : Fin 60) (hr : r.val < 24) : bkC j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bkC] at this; omega

theorem bkV_ne (j : Fin 20) (r : Fin 60) (hr : r.val < 24) : bkV j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bkV] at this; omega

/-- Bank register `HyperRelCosetW.pc`. -/
abbrev rPc : Fin 60 := bkC HyperRelCosetW.pc
/-- Bank register `HyperRelCosetW.pp`. -/
abbrev rPp : Fin 60 := bkC HyperRelCosetW.pp
/-- Bank register `HyperRelCosetW.frontier`. -/
abbrev rFr : Fin 60 := bkC HyperRelCosetW.frontier
/-- Bank register `HyperRelCosetW.res`. -/
abbrev rRes : Fin 60 := bkC HyperRelCosetW.res
/-- Bank register `HyperRelVSetW.pA`. -/
abbrev vPA : Fin 60 := bkV HyperRelVSetW.pA
/-- Bank register `HyperRelVSetW.pp`. -/
abbrev vPp : Fin 60 := bkV HyperRelVSetW.pp
/-- Bank register `HyperRelVSetW.frontier`. -/
abbrev vFr : Fin 60 := bkV HyperRelVSetW.frontier
/-- Bank register `HyperRelVSetW.res`. -/
abbrev vRes : Fin 60 := bkV HyperRelVSetW.res

/-- `HyperRelCosetW` in its bank. -/
def cosetCode : Code .standard 60 := HyperRelCosetW.program.rename bkC
/-- `HyperRelVSetW` in its bank. -/
def vsetCode : Code .standard 60 := HyperRelVSetW.program.rename bkV

/-- One hyperedge: its relabeled coset and vertex set, the tuple, the chain node. -/
def body1 : Code .standard 60 := ram[
  t ← pK + one; t ← t + kk; t ← t + kk; c ← *t; t ← t + one; s ← *t;
  rPc ← c; rPp ← pp; rFr ← frontier; ⟪cosetCode⟫; c ← rRes; frontier ← rFr;
  vPA ← s; vPp ← pp; vFr ← frontier; ⟪vsetCode⟫; s ← vRes; frontier ← vFr;
  u ← frontier; *u ← two; t ← u + one; *t ← two; t ← t + one; *t ← c; t ← t + one; *t ← s;
  nd ← t + one; *nd ← u; t ← nd + one; *t ← chain; chain ← nd; frontier ← t + one;
  kk ← kk + one ]

/-- All hyperedges. -/
def loop1 : Code .standard 60 := .loop (.lt kk tK) body1

/-- One pointer of the set node, from the chain (written going down). -/
def body2 : Code .standard 60 := ram[
  t ← *cur; *dst ← t; dst ← dst - one; t ← cur + one; cur ← *t; ii ← ii + one ]

/-- All pointers. -/
def loop2 : Code .standard 60 := .loop (.lt ii tK) body2

/-- **The relabeled hypergraph** `(K, A)^π`. -/
def program : Code .standard 60 := ram[
  one ← #1; two ← #2; three ← #3; pK ← *px; t ← px + one; pA ← *t; tK ← *pK; chain ← #0;
  kk ← #0; ⟪loop1⟫;
  sk ← frontier; *sk ← three; t ← sk + one; *t ← tK; dst ← t + tK; cur ← chain; ii ← #0;
  ⟪loop2⟫; t ← sk + two; frontier ← t + tK;
  vPA ← pA; vPp ← pp; vFr ← frontier; ⟪vsetCode⟫; sa ← vRes; frontier ← vFr;
  res ← frontier; *res ← two; t ← res + one; *t ← two; t ← t + one; *t ← sk; t ← t + one;
  *t ← sa; frontier ← t + one ]

/-- The instruction bound of one hyperedge (degree `N`, at most `g` generators). -/
def edgeTime (N g : ℕ) : ℕ := HyperRelCosetW.time N g + HyperRelVSetW.time N + 40

/-- The cells of one hyperedge. -/
def edgeAlloc (N g : ℕ) : ℕ := HyperRelCosetW.alloc N g + HyperRelVSetW.alloc N + 6

/-- The instruction bound for degree `N`, `t` hyperedges and `g` generators in all. -/
def time (N t g : ℕ) : ℕ := t * (edgeTime N g + 2) + t * 8 + HyperRelVSetW.time N + 60

/-- The cells used above the frontier. -/
def alloc (N t g : ℕ) : ℕ := t * edgeAlloc N g + t + HyperRelVSetW.alloc N + 8

/-- The invariant of the edge loop after `j` edges. -/
def EInv (w f E Qx Q QK QA : ℕ) {N : ℕ} (K : List (LCoset N × Finset (Fin N)))
    (π : Equiv.Perm (Fin N)) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 60) : Prop :=
  y.regs px = Qx ∧ y.regs pp = Q ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
    y.regs pK = QK ∧ y.regs pA = QA ∧ y.regs tK = K.length ∧ f ≤ y.regs frontier ∧
    y.regs frontier ≤ f + j * E ∧
    HyperObjChainAt w y.mem (y.regs chain) ((K.take j).map (hyperEdgeRel π)).reverse
      (y.regs frontier) ∧
    ∀ a < f, y.mem a = m₀ a

set_option maxHeartbeats 3200000 in
/-- **One hyperedge.** -/
theorem edge_step {w N f E T Qx Q QK QA : ℕ} {K : List (LCoset N × Finset (Fin N))}
    {π : Equiv.Perm (Fin N)} {m₀ : ℕ → ℕ}
    (hK : HyperListAt w m₀ QK K f) (hπ : PermAt w m₀ Q π f)
    (hE : ∀ k (hk : k < K.length),
      HyperRelCosetW.alloc N K[k].1.2.length + HyperRelVSetW.alloc N + 6 ≤ E)
    (hT : ∀ k (hk : k < K.length),
      HyperRelCosetW.time N K[k].1.2.length + HyperRelVSetW.time N + 40 ≤ T)
    (hfit : Fits w (f + K.length * E))
    (y : Data 60) (hy : EInv w f E Qx Q QK QA K π m₀ (y.regs kk) y)
    (hlt : y.regs kk < K.length) :
    ∃ z, ExecWithin w body1 y z T ∧ EInv w f E Qx Q QK QA K π m₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ypx, ypp, yone, ytwo, ythree, ypK, ypA, ytK, ylo, yhi, ych, ylow⟩ := hy
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ v, y.regs chain = v := ⟨_, rfl⟩
  rw [hF] at ylo yhi ych
  rw [hCh] at ych
  have hKf := hK.1
  obtain ⟨hcK, hsK⟩ := hK.2.2 j hlt
  obtain ⟨C0, hC0⟩ : ∃ v, m₀ (QK + 1 + 2 * j) = v := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ v, m₀ (QK + 2 + 2 * j) = v := ⟨_, rfl⟩
  rw [hC0] at hcK
  rw [hS0] at hsK
  have hrc : y.mem (QK + 1 + j + j) = C0 := by
    rw [ylow _ (by omega), ← hC0]; congr 1; omega
  have hrs : y.mem (QK + 1 + j + j + 1) = S0 := by
    rw [ylow _ (by omega), ← hS0]; congr 1; omega
  have hEj := hE j hlt
  have hTj := hT j hlt
  have hjE : (j + 1) * E = j * E + E := by ring
  have hjK : (j + 1) * E ≤ K.length * E := Nat.mul_le_mul_right _ (by omega)
  have f1 : Fits w (QK + 1) := hfit.of_le (by omega)
  have f2 : Fits w (QK + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (QK + 1 + j + j) := hfit.of_le (by omega)
  have f4 : Fits w (QK + 1 + j + j + 1) := hfit.of_le (by omega)
  unfold body1
  wram_exec [ypK, yone, hj, hrc, hrs, ypp, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (HyperRelCosetW.exec (z₁.comap bkC) (N := N) (f := F) (C := K[j].1) (π := π)
      (by show z₁.regs rFr = F; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs rPc) K[j].1 F
          have e : z₁.regs rPc = C0 := by subst hz₁; wram_simp
          rw [e, em₁]; exact (hcK.mono_mem ylow).mono (by omega))
      (by show PermAt w z₁.mem (z₁.regs rPp) π F
          have e : z₁.regs rPp = Q := by subst hz₁; wram_simp
          rw [e, em₁]; exact (hπ.mono_mem ylow).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkC_injective with u₁ ⟨⟨hC₁, hres₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin 60, r.val < 24 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bkC_ne l r hr
  have hC₁' : LCosetAt w u₁.mem (u₁.regs rRes) (hyperRelCoset π K[j].1) (u₁.regs rFr) := hC₁
  have hres₁' : F ≤ u₁.regs rRes := hres₁
  have hfr₁' : u₁.regs rFr ≤ F + HyperRelCosetW.alloc N K[j].1.2.length := hfr₁
  have u₁low : ∀ a < F, u₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  obtain ⟨R1, hR1⟩ : ∃ v, u₁.regs rRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs rFr = v := ⟨_, rfl⟩
  rw [hR1, hF₁] at hC₁'
  rw [hR1] at hres₁'
  rw [hF₁] at hfr₁'
  have hR1f := hC₁'.1
  have u₁s : u₁.regs s = S0 := by rw [k₁ s (by decide)]; subst hz₁; wram_simp
  have u₁pp : u₁.regs pp = Q := by rw [k₁ pp (by decide)]; subst hz₁; wram_simp [ypp]
  wram_exec [hR1, hF₁, u₁s, u₁pp]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (HyperRelVSetW.exec (z₂.comap bkV) (N := N) (f := F₁) (A := K[j].2) (π := π)
      (by show z₂.regs vFr = F₁; subst hz₂; wram_simp)
      (by show VSetAt w z₂.mem (z₂.regs vPA) K[j].2 F₁
          have e : z₂.regs vPA = S0 := by subst hz₂; wram_simp
          rw [e, em₂]
          exact (hsK.mono_mem fun a ha => by rw [u₁low a (by omega), ylow a ha]).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs vPp) π F₁
          have e : z₂.regs vPp = Q := by subst hz₂; wram_simp
          rw [e, em₂]
          exact (hπ.mono_mem fun a ha => by rw [u₁low a (by omega), ylow a ha]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkV_injective with u₂ ⟨⟨hV₂, hres₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin 60, r.val < 24 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun l => bkV_ne l r hr
  have hV₂' : HFObjAt w u₂.mem (u₂.regs vRes) (CanonTransporter.relabelObj π (vsetObj K[j].2))
      (u₂.regs vFr) := hV₂
  have hres₂' : F₁ ≤ u₂.regs vRes := hres₂
  have hfr₂' : u₂.regs vFr ≤ F₁ + HyperRelVSetW.alloc N := hfr₂
  have u₂low : ∀ a < F₁, u₂.mem a = u₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  obtain ⟨R2, hR2⟩ : ∃ v, u₂.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ v, u₂.regs vFr = v := ⟨_, rfl⟩
  rw [hR2, hU] at hV₂'
  rw [hR2] at hres₂'
  rw [hU] at hfr₂'
  have hUlo : R2 < U := by
    cases hV₂'
    omega
  have u₂c : u₂.regs c = R1 := by rw [k₂ c (by decide)]; subst hz₂; wram_simp
  have u₂two : u₂.regs two = 2 := by
    rw [k₂ two (by decide)]; subst hz₂; wram_simp; rw [k₁ two (by decide)]; subst hz₁
    wram_simp [ytwo]
  have u₂one : u₂.regs one = 1 := by
    rw [k₂ one (by decide)]; subst hz₂; wram_simp; rw [k₁ one (by decide)]; subst hz₁
    wram_simp [yone]
  have u₂chain : u₂.regs chain = Ch := by
    rw [k₂ chain (by decide)]; subst hz₂; wram_simp; rw [k₁ chain (by decide)]; subst hz₁
    wram_simp [hCh]
  have u₂kk : u₂.regs kk = j := by
    rw [k₂ kk (by decide)]; subst hz₂; wram_simp; rw [k₁ kk (by decide)]; subst hz₁
    wram_simp [hj]
  have hkeep : ∀ r : Fin 60, r.val < 8 → u₂.regs r = y.regs r := by
    intro r hr
    have n1 : r ≠ c := fun e => by subst e; simp at hr
    have n2 : r ≠ frontier := fun e => by subst e; simp at hr
    have n3 : r ≠ s := fun e => by subst e; simp at hr
    have n4 : r ≠ t := fun e => by subst e; simp at hr
    rw [k₂ r (by omega)]
    subst hz₂
    wram_simp [n1, n2, n3, n4]
    rw [k₁ r (by omega)]
    subst hz₁
    wram_simp [n1, n2, n3, n4]
  have hlist : ((K.take (j + 1)).map (hyperEdgeRel π)).reverse =
      hyperEdgeRel π K[j] :: ((K.take j).map (hyperEdgeRel π)).reverse := by
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hlowU : ∀ a < F, u₂.mem a = y.mem a := fun a ha => by
    rw [u₂low a (by omega), u₁low a ha]
  have f5 : Fits w (U + 1) := hfit.of_le (by omega)
  have f6 : Fits w (U + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (U + 1 + 1 + 1) := hfit.of_le (by omega)
  have f8 : Fits w (U + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f9 : Fits w (U + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f10 : Fits w (U + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f11 : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hU, u₂two, u₂one, u₂c, hR2, u₂chain, u₂kk]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [hkeep px (by decide), ypx]
  · wram_simp; rw [hkeep pp (by decide), ypp]
  · wram_simp; rw [hkeep one (by decide), yone]
  · wram_simp; rw [hkeep two (by decide), ytwo]
  · wram_simp; rw [hkeep three (by decide), ythree]
  · wram_simp; rw [hkeep pK (by decide), ypK]
  · wram_simp; rw [hkeep pA (by decide), ypA]
  · wram_simp; rw [hkeep tK (by decide), ytK]
  · wram_simp; omega
  · wram_simp; omega
  · rw [hlist]
    refine ⟨by wram_simp; omega, ?_, ?_⟩
    · wram_simp
      refine HFObjAt.tuple _ ?_ ?_ ?_ ?_
      · simp only [List.length_cons, List.length_nil]; omega
      · simp only [Function.update_apply]; split_ifs <;> omega
      · simp only [Function.update_apply, List.length_cons, List.length_nil]; split_ifs <;> omega
      · intro i hi
        have hCu₂ : LCosetAt w u₂.mem R1 (hyperRelCoset π K[j].1) F₁ := hC₁'.mono_mem u₂low
        rcases i with _ | _ | i
        · wram_simp
          sw19co_upd
          rw [hyperUpd_eq _ (by omega)]
          show HFObjAt w _ _ (hyperRelCoset π K[j].1).obj _
          refine hyperHFObjAt_mono (HFObjAt.mono_mem (lcosetAt_iff_hfObjAt.1 hCu₂) ?_) ?_
          · intro a ha; sw19co_upd
          · omega
        · wram_simp
          sw19co_upd
          rw [hyperUpd_eq _ (by omega)]
          show HFObjAt w _ _ (CanonTransporter.relabelObj π (vsetObj K[j].2)) _
          refine hyperHFObjAt_mono (HFObjAt.mono_mem hV₂' ?_) ?_
          · intro a ha; sw19co_upd
          · omega
        · simp at hi
    · wram_simp
      refine ((ych.mono_mem fun a ha => ?_).mono (by omega))
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlowU a ha]
  · intro a ha
    wram_simp
    rw [hlowU a (by omega), ylow a ha]

/-- The invariant of the reversal after `jj` pointers (written going down from `F₀ + Nc`). -/
def RInv (x₀ : Data 60) (F₀ Ch Nc : ℕ) (m₀ : ℕ → ℕ) (jj : ℕ) (y : Data 60) : Prop :=
  y.regs dst = F₀ + Nc - jj ∧ y.regs cur = chainCell m₀ Ch jj ∧
    (∀ j' < jj, y.mem (F₀ + Nc - j') = m₀ (chainCell m₀ Ch j')) ∧
    (∀ c, (c ≤ F₀ + Nc - jj ∨ F₀ + Nc < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin 60, r ≠ t → r ≠ dst → r ≠ cur → r ≠ ii → y.regs r = x₀.regs r

/-- One pointer of the reversal. -/
theorem rev_step {w : ℕ} {x₀ : Data 60} {F₀ Ch Nc N : ℕ} {m₀ : ℕ → ℕ} {l : List (HFObj N)}
    (hch : HyperObjChainAt w m₀ Ch l F₀) (hNc : l.length = Nc) (hone : x₀.regs one = 1)
    (hfit : Fits w (F₀ + Nc + 1)) (y : Data 60) (hy : RInv x₀ F₀ Ch Nc m₀ (y.regs ii) y)
    (hlt : y.regs ii < Nc) :
    ∃ z, ExecWithin w body2 y z 6 ∧ RInv x₀ F₀ Ch Nc m₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ydst, ycur, ywr, yfr, yregs⟩ := hy
  have hcell := HyperObjChainAt.cell hch j (by omega)
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r1 : y.mem (chainCell m₀ Ch j) = m₀ (chainCell m₀ Ch j) := yfr _ (Or.inl (by omega))
  have f1 : Fits w (F₀ + Nc - j) := hfit.of_le (by omega)
  have f2 : Fits w (chainCell m₀ Ch j + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body2
  wram_exec [ycur, r1, ydst, yone, hj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    omega
  · wram_simp
    rw [yfr _ (Or.inl (by omega))]
    rfl
  · intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · wram_simp
      exact ywr j' hj'
    · wram_simp
  · intro c hc
    wram_simp
    exact yfr c (by omega)
  · intro r h₁ h₂ h₃ h₄
    wram_simp
    exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 4000000 in
/-- **The relabeled hypergraph on the word RAM.** With an instance `x = (K, A)` at `px`
(`HyperInstAt`) and `π` at `pp` (`PermAt`), of degree `N`, below the frontier `f`, and
`f + alloc N |K| (hyperGens K)` fitting a word, the program writes `relabelObj π (hyperEmb x)`
(`HFObjAt`) at the address in `res` (at least `f`), within `time N |K| (hyperGens K)`
instructions; the frontier ends in `[f, f + alloc …]`, memory below `f` and the inputs are
unchanged. -/
theorem exec {w : ℕ} (x : Data 60) {N f : ℕ} {xi : HyperInst N} {π : Equiv.Perm (Fin N)}
    (hf : x.regs frontier = f) (hx : HyperInstAt w x.mem (x.regs px) xi f)
    (hπ : PermAt w x.mem (x.regs pp) π f)
    (hfit : Fits w (f + alloc N xi.K.length (hyperGens xi.K))) :
    ∃ y, ExecWithin w program x y (time N xi.K.length (hyperGens xi.K)) ∧
      HFObjAt w y.mem (y.regs res) (CanonTransporter.relabelObj π (hyperEmb xi))
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N xi.K.length (hyperGens xi.K) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs px = x.regs px ∧ y.regs pp = x.regs pp := by
  obtain ⟨Qx, hQx⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pp = v := ⟨_, rfl⟩
  rw [hQx] at hx ⊢
  rw [hQ] at hπ ⊢
  obtain ⟨hxf, hK, hA⟩ := hx
  obtain ⟨QK, hQK⟩ : ∃ v, x.mem Qx = v := ⟨_, rfl⟩
  obtain ⟨QA, hQA⟩ : ∃ v, x.mem (Qx + 1) = v := ⟨_, rfl⟩
  rw [hQK] at hK
  rw [hQA] at hA
  have hKf := hK.1
  have hKlen : x.mem QK = xi.K.length := hK.2.1
  obtain ⟨tt, htt⟩ : ∃ v, xi.K.length = v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ v, hyperGens xi.K = v := ⟨_, rfl⟩
  have hal : alloc N tt g = tt * edgeAlloc N g + tt + HyperRelVSetW.alloc N + 8 := rfl
  have htm : time N tt g = tt * (edgeTime N g + 2) + tt * 8 + HyperRelVSetW.time N + 60 := rfl
  rw [htt, hg] at hfit ⊢
  rw [htt] at hKlen hKf
  have f1 : Fits w (Qx + 1) := hfit.of_le (by omega)
  have f2 : Fits w 3 := hfit.of_le (by omega)
  unfold program
  wram_exec [hQx, hQK, hQA, hKlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hE : ∀ k (hk : k < xi.K.length),
      HyperRelCosetW.alloc N xi.K[k].1.2.length + HyperRelVSetW.alloc N + 6 ≤ edgeAlloc N g :=
    fun k hk => by
      have := HyperRelCosetW.alloc_mono (N := N) le_rfl (hg ▸ length_le_hyperGens hk)
      unfold edgeAlloc; omega
  have hT : ∀ k (hk : k < xi.K.length),
      HyperRelCosetW.time N xi.K[k].1.2.length + HyperRelVSetW.time N + 40 ≤ edgeTime N g :=
    fun k hk => by
      have := HyperRelCosetW.time_mono (N := N) le_rfl (hg ▸ length_le_hyperGens hk)
      unfold edgeTime; omega
  have hI₁ : EInv w f (edgeAlloc N g) Qx Q QK QA xi.K π x.mem (y₁.regs kk) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp [hQx], by wram_simp [hQ], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hQx, hQK], by wram_simp [hQx, hQA], by wram_simp [hQK, hKlen, htt],
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, ?_, fun a _ => rfl⟩
    simp only [List.take_zero, List.map_nil, List.reverse_nil]
    trivial
  obtain ⟨y₂, hy₂, ⟨y₂px, y₂pp, y₂one, y₂two, y₂three, -, y₂pA, y₂tK, y₂lo, y₂hi, y₂ch, y₂low⟩,
      -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := tK) (body := body1) (N := tt)
      (T := edgeTime N g) (EInv w f (edgeAlloc N g) Qx Q QK QA xi.K π x.mem)
      (fun z hz => hz.2.2.2.2.2.2.2.1.trans htt)
      (fun z hz hlt => edge_step hK hπ hE hT (hfit.of_le (by rw [htt]; omega)) z hz
        (by rw [htt]; exact hlt)) (by omega) hI₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  rw [← htt, List.take_length] at y₂ch
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ v, y₂.regs chain = v := ⟨_, rfl⟩
  rw [hF₁] at y₂lo y₂hi y₂ch
  rw [hCh] at y₂ch
  rw [htt] at y₂tK
  have hEt : tt * edgeAlloc N g ≤ tt * edgeAlloc N g := le_rfl
  have f3 : Fits w (F₁ + 1 + tt + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hF₁, y₂three, y₂one, y₂tK, hCh]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃i : y₃.regs ii = 0 := by subst hy₃; wram_simp
  have hm₃ : ∀ c, c ≠ F₁ → c ≠ F₁ + 1 → y₃.mem c = y₂.mem c := by
    intro c h₁ h₂; subst hy₃; wram_simp
  have hm₃a : y₃.mem F₁ = 3 := by subst hy₃; wram_simp
  have hm₃b : y₃.mem (F₁ + 1) = tt := by subst hy₃; wram_simp
  have hch₃ : HyperObjChainAt w y₃.mem Ch ((xi.K.map (hyperEdgeRel π)).reverse) F₁ :=
    y₂ch.mono_mem fun a ha => hm₃ a (by omega) (by omega)
  have hlenl : ((xi.K.map (hyperEdgeRel π)).reverse).length = tt := by simp [htt]
  have hI₂ : RInv y₃ (F₁ + 1) Ch tt y₃.mem (y₃.regs ii) y₃ := by
    rw [hy₃i]
    refine ⟨?_, ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl,
      fun r _ _ _ _ => rfl⟩
    · subst hy₃; wram_simp [y₂tK]
    · subst hy₃; wram_simp [hCh]; rfl
  have y₃one : y₃.regs one = 1 := by subst hy₃; wram_simp [y₂one]
  obtain ⟨y₄, hy₄, ⟨-, -, hwr, hfr4, hregs4⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := tK) (body := body2) (N := tt) (T := 6)
      (RInv y₃ (F₁ + 1) Ch tt y₃.mem)
      (fun z hz => by
        rw [hz.2.2.2.2 tK (by decide) (by decide) (by decide) (by decide)]
        subst hy₃; wram_simp [y₂tK])
      (rev_step (hch₃.mono (by omega)) hlenl y₃one (hfit.of_le (by omega))) (by omega) hI₂
  rw [hy₃i, Nat.sub_zero] at hy₄
  have y₄sk : y₄.regs sk = F₁ := by
    rw [hregs4 sk (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  have y₄two : y₄.regs two = 2 := by
    rw [hregs4 two (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂two]
  have y₄tK : y₄.regs tK = tt := by
    rw [hregs4 tK (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂tK]
  have y₄pA : y₄.regs pA = QA := by
    rw [hregs4 pA (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂pA]
  have y₄pp : y₄.regs pp = Q := by
    rw [hregs4 pp (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂pp]
  have y₄px : y₄.regs px = Qx := by
    rw [hregs4 px (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂px]
  have hlow₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [hfr4 c (Or.inl (by omega)), hm₃ c (by omega) (by omega), y₂low c hc]
  have f4 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have f5 : Fits w (F₁ + 2 + tt) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₄ ?_
  wram_exec [y₄sk, y₄two, y₄tK, y₄pA, y₄pp]
  refine WP.name fun z₅ hz₅ => ?_
  have em₅ : z₅.mem = y₄.mem := by subst hz₅; rfl
  wram_call (HyperRelVSetW.exec (z₅.comap bkV) (N := N) (f := F₁ + 2 + tt) (A := xi.A) (π := π)
      (by show z₅.regs vFr = F₁ + 2 + tt; subst hz₅; wram_simp)
      (by show VSetAt w z₅.mem (z₅.regs vPA) xi.A (F₁ + 2 + tt)
          have e : z₅.regs vPA = QA := by subst hz₅; wram_simp
          rw [e, em₅]; exact (hA.mono_mem hlow₄).mono (by omega))
      (by show PermAt w z₅.mem (z₅.regs vPp) π (F₁ + 2 + tt)
          have e : z₅.regs vPp = Q := by subst hz₅; wram_simp
          rw [e, em₅]; exact (hπ.mono_mem hlow₄).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkV_injective with u₅ ⟨⟨hV₅, hres₅, hfr₅, hmem₅, -, -⟩, hframe₅⟩
  have k₅ : ∀ r : Fin 60, r.val < 24 → u₅.regs r = z₅.regs r :=
    fun r hr => hframe₅ r fun l => bkV_ne l r hr
  have hV₅' : HFObjAt w u₅.mem (u₅.regs vRes) (CanonTransporter.relabelObj π (vsetObj xi.A))
      (u₅.regs vFr) := hV₅
  have hres₅' : F₁ + 2 + tt ≤ u₅.regs vRes := hres₅
  have hfr₅' : u₅.regs vFr ≤ F₁ + 2 + tt + HyperRelVSetW.alloc N := hfr₅
  have u₅low : ∀ c < F₁ + 2 + tt, u₅.mem c = y₄.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  obtain ⟨SA, hSA⟩ : ∃ v, u₅.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₅.regs vFr = v := ⟨_, rfl⟩
  rw [hSA, hF₃] at hV₅'
  rw [hSA] at hres₅'
  rw [hF₃] at hfr₅'
  have hSAlo : SA < F₃ := by
    rw [relabelObj_vsetObj] at hV₅'
    cases hV₅'
    omega
  have u₅two : u₅.regs two = 2 := by rw [k₅ two (by decide)]; subst hz₅; wram_simp [y₄two]
  have u₅one : u₅.regs one = 1 := by
    rw [k₅ one (by decide)]; subst hz₅; wram_simp
    rw [hregs4 one (by decide) (by decide) (by decide) (by decide), y₃one]
  have u₅sk : u₅.regs sk = F₁ := by rw [k₅ sk (by decide)]; subst hz₅; wram_simp [y₄sk]
  have u₅px : u₅.regs px = Qx := by rw [k₅ px (by decide)]; subst hz₅; wram_simp [y₄px]
  have u₅pp : u₅.regs pp = Q := by rw [k₅ pp (by decide)]; subst hz₅; wram_simp [y₄pp]
  have f6 : Fits w (F₃ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (F₃ + 1) := hfit.of_le (by omega)
  have f8 : Fits w (F₃ + 1 + 1) := hfit.of_le (by omega)
  have f9 : Fits w (F₃ + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hF₃, u₅two, u₅one, u₅sk, hSA]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [u₅px], by wram_simp [u₅pp]⟩
  · wram_simp
    rw [relabelObj_hyperEmb]
    refine HFObjAt.tuple _ ?_ ?_ ?_ ?_
    · simp only [List.length_cons, List.length_nil]; omega
    · simp only [Function.update_apply]; split_ifs <;> omega
    · simp only [Function.update_apply, List.length_cons, List.length_nil]; split_ifs <;> omega
    · intro i hi
      rcases i with _ | _ | i
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ F₁ (.set (xi.K.map (hyperEdgeRel π))) _
        refine HFObjAt.set _ ?_ ?_ ?_ ?_
        · simp only [List.length_map]; omega
        · sw19co_upd
          rw [u₅low _ (by omega), hfr4 _ (Or.inl (by omega)), hm₃a]
        · sw19co_upd
          rw [u₅low _ (by omega), hfr4 _ (Or.inl (by omega)), hm₃b, List.length_map, htt]
        · intro i hi
          rw [List.length_map, htt] at hi
          have hw := hwr (tt - 1 - i) (by omega)
          rw [show F₁ + 1 + tt - (tt - 1 - i) = F₁ + 2 + i by omega] at hw
          obtain ⟨-, hc2⟩ := HyperObjChainAt.cell hch₃ (tt - 1 - i) (by rw [hlenl]; omega)
          have hrev : ((xi.K.map (hyperEdgeRel π)).reverse)[tt - 1 - i]'(by rw [hlenl]; omega) =
              (xi.K.map (hyperEdgeRel π))[i]'(by simp [htt]; omega) := by
            rw [List.getElem_reverse]
            congr 1
            simp only [List.length_map, htt]
            omega
          rw [hrev] at hc2
          sw19co_upd
          rw [u₅low _ (by omega), hw]
          refine hyperHFObjAt_mono (HFObjAt.mono_mem hc2 ?_) ?_
          · intro a ha
            sw19co_upd
            rw [u₅low a (by omega), hfr4 a (Or.inl (by omega))]
          · omega
      · rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ SA (CanonTransporter.relabelObj π (vsetObj xi.A)) _
        refine hyperHFObjAt_mono (HFObjAt.mono_mem hV₅' ?_) ?_
        · intro a ha; sw19co_upd
        · omega
      · simp at hi
  · wram_simp
    rw [u₅low c (by omega), hlow₄ c hc]

end HyperEmbW

end ShortestVectorLIP.WordRAM.SW19W
