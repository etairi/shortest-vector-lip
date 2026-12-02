import ShortestVectorLIP.WordRAM.SW19.CoApiBranch2

/-!
# [SW19, Lemma 5] on the word RAM: the relabeled object of CL_Diag (M9, W3)

The branch loop of the transitive case of CL_Diag (`BranchResumeW`,
`WordRAM/SW19/CoApiBranch2.lean`) compares the canonical forms `cform (ser O) (diag(A), Δρ) Λ` of
the answers `Λ`; it needs the relabeled object
`(diag(A), Δρ)^π = relabelObj π (reqObj (.diag n A D))` of a request of CL_Diag, written by an
`ObjBuilder 1`. This file implements it. It proves no numbered statement of [SW19] or of the paper.

## The object

`relabelObj π (diag(A), Δρ)` is the tuple of
* the set of the relabeled matched pairs `(π(ṽ_a), π(v_a))`, `a ∈ A` in increasing order
  (`diag_relabelObj_reqObj`, `diag_relabelObj_diagPair`), and
* the coset node of `(ρ π⁻¹, [π s π⁻¹ | s ∈ S])` for `Δρ = (ρ, S)`.

## `DiagObjW` (`4 + 52` registers; `PermInv`, `PermMul`, `ConjGensW` share the bank `32 + j`)

From the request `[1, n, →A, →D]` at `obQ` and `π` (`PermAt`, degree `n + n`) at `obPerm`:
`π⁻¹` (`PermInv`), `ρ π⁻¹` (`PermMul`), `S.map (π · π⁻¹)` (`ConjGensW`), the coset node; then one
pass over the flags of `A` writing for the `l`-th vertex `a` of `A` the eight cells
`[0, π(n + a)] [0, π(a)] [2, 2, →, →]` at `base + 8 l` (`DiagBlockAt`, invariant `BInv`); then the
set node `[3, |A|, →(base + 4), →(base + 12), …]` (invariant `PInv`) and the outer tuple
`[2, 2, →set, →coset]`. `diagObjBuilder : ObjBuilder 1` packages it, with
`time (.diag n A D) = timeOf n |D.2|`, `alloc (.diag n A D) = allocOf n |D.2|`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### Level F: the relabeled object -/

section LevelF

/-- **Relabeling a matched pair** `(ṽ_a, v_a)`. -/
theorem diag_relabelObj_diagPair {n : ℕ} (π : Equiv.Perm (Fin (n + n))) (a : Fin n) :
    CanonTransporter.relabelObj π (diagPair n a) =
      .tuple [.vertex (π (Fin.natAdd n a)), .vertex (π (Fin.castAdd n a))] := by
  simp [diagPair, CanonTransporter.relabelObj, CanonTransporter.relabelList]

/-- **The relabeled object of a request of CL_Diag**: the set of the relabeled matched pairs and
the relabeled coset. -/
theorem diag_relabelObj_reqObj {n : ℕ} (A : Finset (Fin n)) (D : LCoset (n + n))
    (π : Equiv.Perm (Fin (n + n))) :
    CanonTransporter.relabelObj π (reqObj (.diag n A D)) =
      .tuple [.set ((vertexList A).map (CanonTransporter.relabelObj π ∘ diagPair n)),
        .coset (D.1 * π⁻¹) (D.2.map fun s => π * s * π⁻¹)] := by
  show CanonTransporter.relabelObj π (HFObj.pair (diagEmb A) D.1 D.2) = _
  rw [HFObj.pair, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map,
    List.map_cons, List.map_cons, List.map_nil, diagEmb, CanonTransporter.relabelObj,
    CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map, List.map_map]

end LevelF

/-! ### The cells of a relabeled matched pair -/

section Block

/-- **The eight cells of a relabeled matched pair** at `B`: the vertices `[0, u]` and `[0, v]`,
then the tuple `[2, 2, →B, →(B + 2)]` at `B + 4`. -/
def DiagBlockAt (m : ℕ → ℕ) (B u v : ℕ) : Prop :=
  m B = 0 ∧ m (B + 1) = u ∧ m (B + 2) = 0 ∧ m (B + 3) = v ∧ m (B + 4) = 2 ∧ m (B + 5) = 2 ∧
    m (B + 6) = B ∧ m (B + 7) = B + 2

/-- The tuple of a block is the pair of its vertices. -/
theorem DiagBlockAt.hfObjAt {w : ℕ} {m : ℕ → ℕ} {B f N : ℕ} {u v : Fin N}
    (h : DiagBlockAt m B u v) (hf : B + 8 ≤ f) :
    HFObjAt w m (B + 4) (.tuple [.vertex u, .vertex v]) f := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine .tuple _ (by simp; omega) h4 (by simp [h5]) fun i hi => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · show HFObjAt w m (m (B + 4 + 2 + 0)) (.vertex u) f
    rw [show B + 4 + 2 + 0 = B + 6 by omega, h6]
    exact .vertex u (by omega) h0 h1
  · show HFObjAt w m (m (B + 4 + 2 + 1)) (.vertex v) f
    rw [show B + 4 + 2 + 1 = B + 7 by omega, h7]
    exact .vertex v (by omega) h2 h3

/-- A block depends only on its eight cells. -/
theorem DiagBlockAt.frame {m m' : ℕ → ℕ} {B u v : ℕ} (h : DiagBlockAt m B u v)
    (hm : ∀ a, B ≤ a → a < B + 8 → m' a = m a) : DiagBlockAt m' B u v := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hm _ (by omega) (by omega), h0], by rw [hm _ (by omega) (by omega), h1],
    by rw [hm _ (by omega) (by omega), h2], by rw [hm _ (by omega) (by omega), h3],
    by rw [hm _ (by omega) (by omega), h4], by rw [hm _ (by omega) (by omega), h5],
    by rw [hm _ (by omega) (by omega), h6], by rw [hm _ (by omega) (by omega), h7]⟩

/-- A pair node `[2, 2, →X, →Y]` at `p`. -/
theorem diag_hfObjAt_pair {w : ℕ} {m : ℕ → ℕ} {N p f : ℕ} {X Y : HFObj N} (hp : p + 4 ≤ f)
    (h0 : m p = 2) (h1 : m (p + 1) = 2) (hX : HFObjAt w m (m (p + 2)) X f)
    (hY : HFObjAt w m (m (p + 3)) Y f) : HFObjAt w m p (.tuple [X, Y]) f := by
  refine .tuple _ (by simp only [List.length_cons, List.length_nil]; omega) h0 (by simp [h1])
    fun i hi => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · show HFObjAt w m (m (p + 2 + 0)) X f
    simpa using hX
  · show HFObjAt w m (m (p + 2 + 1)) Y f
    rw [show p + 2 + 1 = p + 3 by omega]
    exact hY

end Block

/-! ### `DiagObjW` -/

namespace DiagObjW

open LiftRepF

/-- The degree parameter `n` of the request. -/
abbrev nreg : Fin (4 + 52) := ⟨4, by omega⟩
/-- The focus `A`. -/
abbrev pA : Fin (4 + 52) := ⟨5, by omega⟩
/-- The allowed labelings `D`. -/
abbrev pD : Fin (4 + 52) := ⟨6, by omega⟩
/-- The representative `ρ` of `D`. -/
abbrev prho : Fin (4 + 52) := ⟨7, by omega⟩
/-- The generators `S` of `D`. -/
abbrev pS : Fin (4 + 52) := ⟨8, by omega⟩
/-- `π⁻¹`. -/
abbrev pinv : Fin (4 + 52) := ⟨9, by omega⟩
/-- `ρ π⁻¹`. -/
abbrev prep : Fin (4 + 52) := ⟨10, by omega⟩
/-- `S.map (π · π⁻¹)`. -/
abbrev pgen : Fin (4 + 52) := ⟨11, by omega⟩
/-- The coset node. -/
abbrev cnode : Fin (4 + 52) := ⟨12, by omega⟩
/-- The first block. -/
abbrev base : Fin (4 + 52) := ⟨13, by omega⟩
/-- The number of blocks written. -/
abbrev j : Fin (4 + 52) := ⟨14, by omega⟩
/-- The vertex scanned. -/
abbrev i : Fin (4 + 52) := ⟨15, by omega⟩
/-- The next block. -/
abbrev ad : Fin (4 + 52) := ⟨16, by omega⟩
/-- Scratch. -/
abbrev t : Fin (4 + 52) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev u : Fin (4 + 52) := ⟨18, by omega⟩
/-- Scratch. -/
abbrev s : Fin (4 + 52) := ⟨19, by omega⟩
/-- Constant one. -/
abbrev one : Fin (4 + 52) := ⟨20, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (4 + 52) := ⟨21, by omega⟩
/-- Constant two. -/
abbrev two : Fin (4 + 52) := ⟨22, by omega⟩
/-- Constant three. -/
abbrev three : Fin (4 + 52) := ⟨23, by omega⟩
/-- Constant four. -/
abbrev four : Fin (4 + 52) := ⟨24, by omega⟩
/-- Constant eight. -/
abbrev eight : Fin (4 + 52) := ⟨25, by omega⟩
/-- The set node. -/
abbrev snode : Fin (4 + 52) := ⟨26, by omega⟩
/-- Its first pointer. -/
abbrev sdst : Fin (4 + 52) := ⟨27, by omega⟩
/-- The pointer index. -/
abbrev kk : Fin (4 + 52) := ⟨28, by omega⟩
/-- The next pointer. -/
abbrev ptr : Fin (4 + 52) := ⟨29, by omega⟩

/-- The shared bank for routines with twelve registers: register `j` is `32 + j`. -/
def bank12 (j : Fin 12) : Fin (4 + 52) := ⟨32 + j.val, by have := j.2; omega⟩
/-- The shared bank for routines with twenty-four registers: register `j` is `32 + j`. -/
def bank24 (j : Fin 24) : Fin (4 + 52) := ⟨32 + j.val, by have := j.2; omega⟩

theorem bank12_injective : bank12.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bank12] at this; exact Fin.ext (by omega)
theorem bank24_injective : bank24.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bank24] at this; exact Fin.ext (by omega)
theorem bank12_ne (j : Fin 12) (r : Fin (4 + 52)) (hr : r.val < 32) : bank12 j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bank12] at this; omega
theorem bank24_ne (j : Fin 24) (r : Fin (4 + 52)) (hr : r.val < 32) : bank24 j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bank24] at this; omega

/-- `PermInv.pa` in its bank. -/
abbrev iPa : Fin (4 + 52) := bank12 PermInv.pa
/-- `PermInv.frontier` in its bank. -/
abbrev iFr : Fin (4 + 52) := bank12 PermInv.frontier
/-- `PermInv.res` in its bank. -/
abbrev iRes : Fin (4 + 52) := bank12 PermInv.res
/-- `PermMul.pa` in its bank. -/
abbrev mPa : Fin (4 + 52) := bank12 PermMul.pa
/-- `PermMul.pb` in its bank. -/
abbrev mPb : Fin (4 + 52) := bank12 PermMul.pb
/-- `PermMul.frontier` in its bank. -/
abbrev mFr : Fin (4 + 52) := bank12 PermMul.frontier
/-- `PermMul.res` in its bank. -/
abbrev mRes : Fin (4 + 52) := bank12 PermMul.res
/-- `ConjGensW.ph` in its bank. -/
abbrev cPh : Fin (4 + 52) := bank24 ConjGensW.ph
/-- `ConjGensW.phi` in its bank. -/
abbrev cPhi : Fin (4 + 52) := bank24 ConjGensW.phi
/-- `ConjGensW.px` in its bank. -/
abbrev cPx : Fin (4 + 52) := bank24 ConjGensW.px
/-- `ConjGensW.frontier` in its bank. -/
abbrev cFr : Fin (4 + 52) := bank24 ConjGensW.frontier
/-- `ConjGensW.res` in its bank. -/
abbrev cRes : Fin (4 + 52) := bank24 ConjGensW.res

/-- `PermInv` in its bank. -/
def invCode : Code .standard (4 + 52) := PermInv.program.rename bank12
/-- `PermMul` in its bank. -/
def mulCode : Code .standard (4 + 52) := PermMul.program.rename bank12
/-- `ConjGensW` in its bank. -/
def conjCode : Code .standard (4 + 52) := ConjGensW.program.rename bank24

/-- One vertex: if it lies in `A`, its block `[0, π(n + a)] [0, π(a)] [2, 2, →, →]`. -/
def blockBody : Code .standard (4 + 52) := ram[
  t ← pA + one; t ← t + i; t ← *t;
  if t = one then [
    *ad ← zero;
    t ← ad + one; u ← obPerm + one; u ← u + nreg; u ← u + i; u ← *u; *t ← u;
    t ← ad + two; *t ← zero;
    t ← ad + three; u ← obPerm + one; u ← u + i; u ← *u; *t ← u;
    t ← ad + four; *t ← two;
    t ← t + one; *t ← two;
    t ← t + one; *t ← ad;
    t ← t + one; s ← ad + two; *t ← s;
    ad ← ad + eight; j ← j + one ]
  else [ t ← t ];
  i ← i + one ]

/-- All vertices. -/
def blockLoop : Code .standard (4 + 52) := .loop (.lt i nreg) blockBody

/-- One pointer of the set node. -/
def ptrBody : Code .standard (4 + 52) := ram[
  t ← sdst + kk; *t ← ptr; ptr ← ptr + eight; kk ← kk + one ]

/-- All pointers. -/
def ptrLoop : Code .standard (4 + 52) := .loop (.lt kk j) ptrBody

/-- **The relabeled object of a request of CL_Diag.** -/
def program : Code .standard (4 + 52) := ram[
  one ← #1; t ← obQ + one; t ← t + one; t ← t + one; pD ← *t;
  t ← pD + one; prho ← *t; t ← t + one; pS ← *t;
  iPa ← obPerm; iFr ← obFr; ⟪invCode⟫; pinv ← iRes; obFr ← iFr;
  mPa ← prho; mPb ← pinv; mFr ← obFr; ⟪mulCode⟫; prep ← mRes; obFr ← mFr;
  cPh ← obPerm; cPhi ← pinv; cPx ← pS; cFr ← obFr; ⟪conjCode⟫; pgen ← cRes; obFr ← cFr;
  one ← #1; zero ← #0; two ← #2; three ← #3; four ← #4; eight ← #8;
  t ← obQ + one; nreg ← *t; t ← t + one; pA ← *t;
  cnode ← obFr; *cnode ← one; t ← cnode + one; *t ← prep; t ← t + one; *t ← pgen;
  base ← t + one; ad ← base; j ← #0; i ← #0; ⟪blockLoop⟫;
  snode ← ad; *snode ← three; t ← snode + one; *t ← j; sdst ← snode + two;
  ptr ← base + four; kk ← #0; ⟪ptrLoop⟫;
  t ← sdst + j; obRes ← t; *obRes ← two; t ← t + one; *t ← two; t ← t + one; *t ← snode;
  t ← t + one; *t ← cnode; t ← t + one; obFr ← t ]

/-- The instruction bound for the parameter `n` (ground set `n + n`) and `s` generators. -/
def timeOf (n s : ℕ) : ℕ :=
  PermInv.time (n + n) + PermMul.time (n + n) + ConjGensW.time (n + n) s + 40 * n + 80

/-- The cells used for the parameter `n` and `s` generators. -/
def allocOf (n s : ℕ) : ℕ :=
  PermInv.alloc (n + n) + PermMul.alloc (n + n) + ConjGensW.alloc (n + n) s + 9 * n + 16

theorem timeOf_mono {n n' s s' : ℕ} (hn : n ≤ n') (hs : s ≤ s') : timeOf n s ≤ timeOf n' s' := by
  unfold timeOf PermInv.time PermMul.time ConjGensW.time
  have : s * (18 * (n + n) + 40) ≤ s' * (18 * (n' + n') + 40) :=
    Nat.mul_le_mul hs (by omega)
  omega

theorem allocOf_mono {n n' s s' : ℕ} (hn : n ≤ n') (hs : s ≤ s') :
    allocOf n s ≤ allocOf n' s' := by
  unfold allocOf PermInv.alloc PermMul.alloc ConjGensW.alloc
  have : s * (2 * (n + n + 1)) ≤ s' * (2 * (n' + n' + 1)) := Nat.mul_le_mul hs (by omega)
  omega

/-! #### The blocks -/

/-- The invariant of the pass after the vertices below `k` (`x₀` the data at its start, the
blocks from `Bs`). -/
def BInv {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin (n + n))) (x₀ : Data (4 + 52))
    (Bs k : ℕ) (y : Data (4 + 52)) : Prop :=
  y.regs j = (preIn A k).length ∧ y.regs ad = Bs + 8 * (preIn A k).length ∧
    (∀ l (hl : l < (preIn A k).length), DiagBlockAt y.mem (Bs + 8 * l)
      (π (Fin.natAdd n (preIn A k)[l])) (π (Fin.castAdd n (preIn A k)[l]))) ∧
    (∀ a, ¬(Bs ≤ a ∧ a < Bs + 8 * (preIn A k).length) → y.mem a = x₀.mem a) ∧
    ∀ r : Fin (4 + 52), r ≠ j → r ≠ ad → r ≠ i → r ≠ t → r ≠ u → r ≠ s → y.regs r = x₀.regs r

set_option maxHeartbeats 2000000 in
theorem block_step {w n Pa P Bs : ℕ} {A : Finset (Fin n)} {π : Equiv.Perm (Fin (n + n))}
    {x₀ : Data (4 + 52)} (hA : VSetAt w x₀.mem Pa A Bs) (hπ : PermAt w x₀.mem P π Bs)
    (hpA : x₀.regs pA = Pa) (hP : x₀.regs obPerm = P) (hn : x₀.regs nreg = n)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (htwo : x₀.regs two = 2)
    (hthree : x₀.regs three = 3) (hfour : x₀.regs four = 4) (height : x₀.regs eight = 8)
    (hfit : Fits w (Bs + 8 * n + 8)) (y : Data (4 + 52)) (hy : BInv A π x₀ Bs (y.regs i) y)
    (hlt : y.regs i < n) :
    ∃ z, ExecWithin w blockBody y z 32 ∧ BInv A π x₀ Bs (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yj, yad, hblk, hrest, yregs⟩ := hy
  have hAf := hA.1
  have hπf := hπ.1
  have hlen := length_preIn_le A k
  have ypA : y.regs pA = Pa := by rw [yregs pA (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hpA]
  have yP : y.regs obPerm = P := by rw [yregs obPerm (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hP]
  have yn : y.regs nreg = n := by rw [yregs nreg (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hn]
  have yone : y.regs one = 1 := by rw [yregs one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by rw [yregs zero (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hzero]
  have ytwo : y.regs two = 2 := by rw [yregs two (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), htwo]
  have ythree : y.regs three = 3 := by rw [yregs three (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hthree]
  have yfour : y.regs four = 4 := by rw [yregs four (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hfour]
  have yeight : y.regs eight = 8 := by rw [yregs eight (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), height]
  have hflag : y.mem (Pa + 1 + k) = if (⟨k, hlt⟩ : Fin n) ∈ A then 1 else 0 := by
    rw [hrest _ (by omega)]; exact hA.2.2 ⟨k, hlt⟩
  have hv1 : y.mem (P + 1 + n + k) = (π (Fin.natAdd n ⟨k, hlt⟩) : ℕ) := by
    rw [hrest _ (by omega), ← hπ.2.2 (Fin.natAdd n ⟨k, hlt⟩)]
    congr 1
    simp only [Fin.val_natAdd]
    omega
  have hv2 : y.mem (P + 1 + k) = (π (Fin.castAdd n ⟨k, hlt⟩) : ℕ) := by
    rw [hrest _ (by omega), ← hπ.2.2 (Fin.castAdd n ⟨k, hlt⟩)]
    rfl
  have f1 : Fits w (Pa + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1 + n + k) := hfit.of_le (by omega)
  have f3 : Fits w (Bs + 8 * (preIn A k).length + 8) := hfit.of_le (by omega)
  have f4 : Fits w (k + 1) := hfit.of_le (by omega)
  have f5 : Fits w ((preIn A k).length + 1) := hfit.of_le (by omega)
  have hpre := preIn_succ A hlt
  unfold blockBody
  by_cases hkA : (⟨k, hlt⟩ : Fin n) ∈ A
  · rw [ite_eq_left hkA] at hflag hpre
    wram_exec [ypA, hk, hflag, yone, yad, yzero, yP, yn, hv1, ytwo, ythree, hv2, yfour, yeight,
      yj]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp; rw [hpre, List.length_append, List.length_singleton]
    · wram_simp; rw [hpre, List.length_append, List.length_singleton]; omega
    · rw [hpre]
      intro l hl
      rw [List.length_append, List.length_singleton] at hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
      · rw [List.getElem_append_left hl']
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hblk l hl'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · wram_simp; exact b0
        · wram_simp; exact b1
        · wram_simp; exact b2
        · wram_simp; exact b3
        · wram_simp; exact b4
        · wram_simp; exact b5
        · wram_simp; exact b6
        · wram_simp; exact b7
      · rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · wram_simp
        · wram_simp
        · wram_simp
        · wram_simp
        · wram_simp
        · wram_simp
        · wram_simp
        · wram_simp
    · rw [hpre, List.length_append, List.length_singleton]
      intro a ha
      wram_simp
      exact hrest a (by omega)
    · intro r h₁ h₂ h₃ h₄ h₅ h₆
      wram_simp
      exact yregs r h₁ h₂ h₃ h₄ h₅ h₆
  · rw [ite_eq_right hkA] at hflag hpre
    rw [List.append_nil] at hpre
    wram_exec [ypA, hk, hflag, yone]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp; rw [hpre, yj]
    · wram_simp; rw [hpre, yad]
    · rw [hpre]
      intro l hl
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hblk l hl
      exact ⟨by wram_simp; exact b0, by wram_simp; exact b1, by wram_simp; exact b2,
        by wram_simp; exact b3, by wram_simp; exact b4, by wram_simp; exact b5,
        by wram_simp; exact b6, by wram_simp; exact b7⟩
    · rw [hpre]
      intro a ha
      wram_simp
      exact hrest a ha
    · intro r h₁ h₂ h₃ h₄ h₅ h₆
      wram_simp
      exact yregs r h₁ h₂ h₃ h₄ h₅ h₆

/-! #### The pointers of the set node -/

/-- The invariant of the pointers after `k` of them (`Sd` the first pointer, the blocks from
`Bs`). -/
def PInv (x₀ : Data (4 + 52)) (Sd Bs k : ℕ) (y : Data (4 + 52)) : Prop :=
  y.regs ptr = Bs + 8 * k + 4 ∧ (∀ l < k, y.mem (Sd + l) = Bs + 8 * l + 4) ∧
    (∀ a, ¬(Sd ≤ a ∧ a < Sd + k) → y.mem a = x₀.mem a) ∧
    ∀ r : Fin (4 + 52), r ≠ ptr → r ≠ kk → r ≠ t → y.regs r = x₀.regs r

theorem ptr_step {w Sd Bs L : ℕ} {x₀ : Data (4 + 52)} (hsd : x₀.regs sdst = Sd)
    (height : x₀.regs eight = 8) (hone : x₀.regs one = 1) (hBS : Bs + 8 * L + 2 ≤ Sd)
    (hfit : Fits w (Sd + L + 4))
    (y : Data (4 + 52)) (hy : PInv x₀ Sd Bs (y.regs kk) y) (hlt : y.regs kk < L) :
    ∃ z, ExecWithin w ptrBody y z 4 ∧ PInv x₀ Sd Bs (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yptr, hdone, hrest, yregs⟩ := hy
  have ysd : y.regs sdst = Sd := by rw [yregs sdst (by decide) (by decide) (by decide), hsd]
  have yeight : y.regs eight = 8 := by
    rw [yregs eight (by decide) (by decide) (by decide), height]
  have yone : y.regs one = 1 := by rw [yregs one (by decide) (by decide) (by decide), hone]
  have f1 : Fits w (Sd + k) := hfit.of_le (by omega)
  have f2 : Fits w (Bs + 8 * k + 4 + 8) := hfit.of_le (by omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by omega)
  obtain ⟨hc', -⟩ := prefix_write_step (e := fun l => Bs + 8 * l + 4) hdone hrest
    (z := Function.update y.mem (Sd + k) (Bs + 8 * k + 4)) rfl
  unfold ptrBody
  wram_exec [ysd, hk, yptr, yeight, yone]
  refine ⟨⟨by wram_simp; omega, fun l hl => ?_, fun a ha => ?_, fun r h₁ h₂ h₃ => ?_⟩,
    by wram_simp⟩
  · wram_simp; exact hc' l hl
  · wram_simp; exact hrest a (by omega)
  · wram_simp; exact yregs r h₁ h₂ h₃

/-! #### The program -/

set_option maxHeartbeats 16000000 in
/-- **The relabeled object of a request of CL_Diag on the word RAM.** With the request
`.diag n A D` at `obQ` (`CoReqAt`) and `π` at `obPerm` (`PermAt`, degree `n + n`), below the
frontier `f`, and `f + allocOf n |D.2|` fitting a word, the program writes
`relabelObj π (reqObj (.diag n A D))` (`HFObjAt`, all nodes fresh) at the address in `obRes`,
within `timeOf n |D.2|` instructions; the frontier ends in `[f, f + allocOf n |D.2|]`, memory below
`f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data (4 + 52)) {f n : ℕ} {A : Finset (Fin n)} {D : LCoset (n + n)}
    {π : Equiv.Perm (Fin (n + n))} (hf : x.regs obFr = f)
    (hq : CoReqAt w x.mem (x.regs obQ) (.diag n A D) f) (hπ : PermAt w x.mem (x.regs obPerm) π f)
    (hfit : Fits w (f + allocOf n D.2.length)) :
    ∃ y, ExecWithin w program x y (timeOf n D.2.length) ∧
      HFObjAt w y.mem (y.regs obRes) (CanonTransporter.relabelObj π (reqObj (.diag n A D)))
        (y.regs obFr) ∧
      f ≤ y.regs obFr ∧ y.regs obFr ≤ f + allocOf n D.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs obQ = x.regs obQ ∧ y.regs obPerm = x.regs obPerm := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs obQ = v := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ v, x.regs obPerm = v := ⟨_, rfl⟩
  rw [hQ] at hq
  rw [hP] at hπ
  obtain ⟨hQf, -, hN, hA, hD⟩ := hq
  have hN' : x.mem (Q + 1) = n := hN
  obtain ⟨Pa, hPa⟩ : ∃ v, x.mem (Q + 2) = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.mem (Q + 3) = v := ⟨_, rfl⟩
  have hA' : VSetAt w x.mem Pa A f := by rw [← hPa]; exact hA
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hD
  obtain ⟨R, hR⟩ : ∃ v, x.mem (Pd + 1) = v := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ v, x.mem (Pd + 2) = v := ⟨_, rfl⟩
  have hρ : PermAt w x.mem R D.1 f := by rw [← hR]; exact hD'.rep
  have hS : PermListAt w x.mem Sp D.2 f := by rw [← hSp]; exact hD'.gens
  have hPdf := hD'.1
  have hal : allocOf n D.2.length = PermInv.alloc (n + n) + PermMul.alloc (n + n) +
      ConjGensW.alloc (n + n) D.2.length + 9 * n + 16 := rfl
  have hIA : PermInv.alloc (n + n) = n + n + 1 := rfl
  have hMA : PermMul.alloc (n + n) = n + n + 1 := rfl
  have hlenA : (vertexList A).length ≤ n := length_vertexList_le A
  have f8 : Fits w 8 := hfit.of_le (by omega)
  have fQ : Fits w (Q + 3) := hfit.of_le (by omega)
  have fPd : Fits w (Pd + 2) := hfit.of_le (by omega)
  unfold program
  -- `π⁻¹`
  wram_exec [hQ, hPd, hR, hSp, hP, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PermInv.exec (z₁.comap bank12) (N := n + n) (σ := π) (f := f)
      (by show z₁.regs iFr = f; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs iPa) π f; rw [em₁]; subst hz₁; wram_simp; exact hπ)
      (hfit.of_le (by omega)))
    renamed bank12_injective with u₁ ⟨⟨hres₁, hinv₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (4 + 52), r.val < 32 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bank12_ne l r hr
  have hres₁' : u₁.regs iRes = f := hres₁
  have hinv₁' : PermAt w u₁.mem f π⁻¹ (u₁.regs iFr) := hinv₁
  have hfr₁' : u₁.regs iFr ≤ f + PermInv.alloc (n + n) := hfr₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs iFr = v := ⟨_, rfl⟩
  rw [hF₁] at hinv₁' hfr₁'
  have hF₁lo : f + 1 + (n + n) ≤ F₁ := hinv₁'.1
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁R : u₁.regs prho = R := by rw [k₁ prho (by decide)]; subst hz₁; wram_simp
  have u₁S : u₁.regs pS = Sp := by rw [k₁ pS (by decide)]; subst hz₁; wram_simp
  have u₁P : u₁.regs obPerm = P := by rw [k₁ obPerm (by decide)]; subst hz₁; wram_simp [hP]
  have u₁Q : u₁.regs obQ = Q := by rw [k₁ obQ (by decide)]; subst hz₁; wram_simp [hQ]
  -- `ρ π⁻¹`
  wram_exec [hres₁', hF₁, u₁R]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (PermMul.exec (z₂.comap bank12) (N := n + n) (σ := D.1) (τ := π⁻¹) (f := F₁)
      (by show z₂.regs mFr = F₁; subst hz₂; wram_simp)
      (by show PermAt w z₂.mem (z₂.regs mPa) D.1 F₁
          have e : z₂.regs mPa = R := by subst hz₂; wram_simp [u₁R]
          rw [em₂, e]; exact (hρ.mono_mem u₁low).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs mPb) π⁻¹ F₁
          have e : z₂.regs mPb = f := by subst hz₂; wram_simp
          rw [em₂, e]; exact hinv₁')
      (hfit.of_le (by omega)))
    renamed bank12_injective with u₂ ⟨⟨hres₂, hrep₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin (4 + 52), r.val < 32 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun l => bank12_ne l r hr
  have hres₂' : u₂.regs mRes = F₁ := hres₂
  have hrep₂' : PermAt w u₂.mem F₁ (D.1 * π⁻¹) (u₂.regs mFr) := hrep₂
  have hfr₂' : u₂.regs mFr ≤ F₁ + PermMul.alloc (n + n) := hfr₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs mFr = v := ⟨_, rfl⟩
  rw [hF₂] at hrep₂' hfr₂'
  have hF₂lo : F₁ + 1 + (n + n) ≤ F₂ := hrep₂'.1
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂S : u₂.regs pS = Sp := by rw [k₂ pS (by decide)]; subst hz₂; wram_simp [u₁S]
  have u₂P : u₂.regs obPerm = P := by rw [k₂ obPerm (by decide)]; subst hz₂; wram_simp [u₁P]
  have u₂Q : u₂.regs obQ = Q := by rw [k₂ obQ (by decide)]; subst hz₂; wram_simp [u₁Q]
  have u₂inv : u₂.regs pinv = f := by rw [k₂ pinv (by decide)]; subst hz₂; wram_simp
  -- `S.map (π · π⁻¹)`
  wram_exec [hres₂', hF₂, u₂S, u₂P, u₂inv]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (ConjGensW.exec (z₃.comap bank24) (N := n + n) (X := D.2) (h := π) (f := F₂)
      (by show z₃.regs cFr = F₂; subst hz₃; wram_simp)
      (by show PermAt w z₃.mem (z₃.regs cPh) π F₂
          have e : z₃.regs cPh = P := by subst hz₃; wram_simp [u₂P]
          rw [em₃, e]
          exact ((hπ.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono
            (by omega)))
      (by show PermAt w z₃.mem (z₃.regs cPhi) π⁻¹ F₂
          have e : z₃.regs cPhi = f := by subst hz₃; wram_simp [u₂inv]
          rw [em₃, e]
          exact (hinv₁'.mono_mem u₂low).mono (by omega))
      (by show PermListAt w z₃.mem (z₃.regs cPx) D.2 F₂
          have e : z₃.regs cPx = Sp := by subst hz₃; wram_simp [u₂S]
          rw [em₃, e]
          exact ((hS.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono
            (by omega)))
      (hfit.of_le (by omega)))
    renamed bank24_injective with u₃ ⟨⟨hres₃, hgen₃, hfr₃, hmem₃, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ r : Fin (4 + 52), r.val < 32 → u₃.regs r = z₃.regs r :=
    fun r hr => hframe₃ r fun l => bank24_ne l r hr
  have hres₃' : u₃.regs cRes = F₂ := hres₃
  have hgen₃' : PermListAt w u₃.mem F₂ (D.2.map fun s => π * s * π⁻¹) (u₃.regs cFr) := hgen₃
  have hfr₃' : u₃.regs cFr = F₂ + ConjGensW.alloc (n + n) D.2.length := hfr₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₃.regs cFr = v := ⟨_, rfl⟩
  rw [hF₃] at hgen₃' hfr₃'
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃P : u₃.regs obPerm = P := by rw [k₃ obPerm (by decide)]; subst hz₃; wram_simp [u₂P]
  have u₃Q : u₃.regs obQ = Q := by rw [k₃ obQ (by decide)]; subst hz₃; wram_simp [u₂Q]
  have u₃rep : u₃.regs prep = F₁ := by rw [k₃ prep (by decide)]; subst hz₃; wram_simp
  have u₃low' : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), u₂low c (by omega), u₁low c hc]
  have hN₃ : u₃.mem (Q + 1) = n := by rw [u₃low' _ (by omega), hN']
  have hPa₃ : u₃.mem (Q + 2) = Pa := by rw [u₃low' _ (by omega), hPa]
  have fF₃ : Fits w (F₃ + 3) := hfit.of_le (by omega)
  -- the coset node, then the blocks
  wram_exec [hres₃', hF₃, u₃Q, hN₃, hPa₃, u₃rep]
  refine WP.name fun y₄ hy₄ => ?_
  have hy₄i : y₄.regs i = 0 := by subst hy₄; wram_simp
  obtain ⟨Bs, hBs⟩ : ∃ v, v = F₃ + 3 := ⟨_, rfl⟩
  have hm₄ : ∀ c, c < F₃ → y₄.mem c = u₃.mem c := fun c hc => by
    subst hy₄; wram_simp
  have y₄low : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [hm₄ c (by omega), u₃low' c hc]
  have y₄A : VSetAt w y₄.mem Pa A Bs := (hA'.mono_mem y₄low).mono (by omega)
  have y₄π : PermAt w y₄.mem P π Bs := (hπ.mono_mem y₄low).mono (by omega)
  have hI₄ : BInv A π y₄ Bs (y₄.regs i) y₄ := by
    rw [hy₄i]
    refine ⟨by subst hy₄; wram_simp; simp [preIn_zero],
      by subst hy₄; wram_simp; simp only [preIn_zero, List.length_nil]; omega,
      fun l hl => absurd hl (by simp [preIn_zero]), fun a _ => rfl,
      fun r _ _ _ _ _ _ => rfl⟩
  obtain ⟨y₅, hy₅, ⟨y₅j, y₅ad, hblk₅, hrest₅, y₅regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nreg) (body := blockBody) (N := n) (T := 32)
      (BInv A π y₄ Bs)
      (fun z hz => by
        rw [hz.2.2.2.2 nreg (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]
        subst hy₄; wram_simp)
      (block_step y₄A y₄π (by subst hy₄; wram_simp) (by subst hy₄; wram_simp [u₃P])
        (by subst hy₄; wram_simp) (by subst hy₄; wram_simp) (by subst hy₄; wram_simp)
        (by subst hy₄; wram_simp) (by subst hy₄; wram_simp) (by subst hy₄; wram_simp)
        (by subst hy₄; wram_simp) (hfit.of_le (by omega)))
      (by omega) hI₄
  rw [hy₄i, Nat.sub_zero] at hy₅
  rw [preIn_self] at y₅j y₅ad hblk₅ hrest₅
  obtain ⟨L, hL⟩ : ∃ v, v = (vertexList A).length := ⟨_, rfl⟩
  rw [← hL] at y₅j y₅ad hrest₅
  have hy₅k : ∀ r : Fin (4 + 52), r ≠ j → r ≠ ad → r ≠ i → r ≠ t → r ≠ u → r ≠ s →
      y₅.regs r = y₄.regs r := y₅regs
  have y₅one : y₅.regs one = 1 := by
    rw [hy₅k one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp
  have y₅two : y₅.regs two = 2 := by
    rw [hy₅k two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp
  have y₅three : y₅.regs three = 3 := by
    rw [hy₅k three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp
  have y₅four : y₅.regs four = 4 := by
    rw [hy₅k four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp
  have y₅eight : y₅.regs eight = 8 := by
    rw [hy₅k eight (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp
  have y₅base : y₅.regs base = Bs := by
    rw [hy₅k base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp; omega
  have y₅cnode : y₅.regs cnode = F₃ := by
    rw [hy₅k cnode (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp
  have y₅P : y₅.regs obPerm = P := by
    rw [hy₅k obPerm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp [u₃P]
  have y₅Q : y₅.regs obQ = Q := by
    rw [hy₅k obQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₄; wram_simp [u₃Q]
  -- the coset node, as an object
  have hcos : HFObjAt w y₅.mem F₃ (.coset (D.1 * π⁻¹) (D.2.map fun s => π * s * π⁻¹)) Bs := by
    have e0 : y₅.mem F₃ = 1 := by rw [hrest₅ _ (by omega)]; subst hy₄; wram_simp
    have e1 : y₅.mem (F₃ + 1) = F₁ := by rw [hrest₅ _ (by omega)]; subst hy₄; wram_simp
    have e2 : y₅.mem (F₃ + 2) = F₂ := by rw [hrest₅ _ (by omega)]; subst hy₄; wram_simp
    refine .coset _ _ (by omega) e0 ?_ ?_
    · rw [e1]
      refine (hrep₂'.mono_mem fun c hc => ?_).mono (by omega)
      rw [hrest₅ _ (by omega), hm₄ c (by omega), u₃low c (by omega)]
    · rw [e2]
      refine (hgen₃'.mono_mem fun c hc => ?_).mono (by omega)
      rw [hrest₅ _ (by omega), hm₄ c (by omega)]
  have y₅low : ∀ c < f, y₅.mem c = x.mem c := fun c hc => by
    rw [hrest₅ _ (by omega), y₄low c hc]
  -- the set node and its pointers
  have fS : Fits w (Bs + 8 * L + 2) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₅ ?_
  wram_exec [y₅ad, y₅three, y₅one, y₅j, y₅two, y₅base, y₅four]
  refine WP.name fun y₆ hy₆ => ?_
  have hy₆k : y₆.regs kk = 0 := by subst hy₆; wram_simp
  obtain ⟨Sn, hSn⟩ : ∃ v, v = Bs + 8 * L := ⟨_, rfl⟩
  have hI₆ : PInv y₆ (Sn + 2) Bs (y₆.regs kk) y₆ := by
    rw [hy₆k]
    refine ⟨by subst hy₆; wram_simp, fun l hl => absurd hl (Nat.not_lt_zero _), fun a _ => rfl,
      fun r _ _ _ => rfl⟩
  obtain ⟨y₇, hy₇, ⟨-, hptr₇, hrest₇, y₇regs⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := j) (body := ptrBody) (N := L) (T := 4)
      (PInv y₆ (Sn + 2) Bs)
      (fun z hz => by
        rw [hz.2.2.2 j (by decide) (by decide) (by decide)]
        subst hy₆; wram_simp [y₅j])
      (ptr_step (by subst hy₆; wram_simp; omega) (by subst hy₆; wram_simp [y₅eight])
        (by subst hy₆; wram_simp [y₅one]) (by omega) (hfit.of_le (by omega)))
      (by omega) hI₆
  rw [hy₆k, Nat.sub_zero] at hy₇
  have hm₆ : ∀ c, c < Sn → y₆.mem c = y₅.mem c := fun c hc => by subst hy₆; wram_simp
  have y₆s0 : y₆.mem Sn = 3 := by subst hSn hy₆; wram_simp
  have y₆s1 : y₆.mem (Sn + 1) = L := by subst hSn hy₆; wram_simp
  have hy₇k : ∀ r : Fin (4 + 52), r ≠ ptr → r ≠ kk → r ≠ t → y₇.regs r = y₆.regs r := y₇regs
  -- the set, as an object
  have hset : HFObjAt w y₇.mem Sn
      (.set ((vertexList A).map (CanonTransporter.relabelObj π ∘ diagPair n)))
      (Sn + 2 + L) := by
    refine .set _ (by rw [List.length_map]; omega) (by rw [hrest₇ _ (by omega), y₆s0])
      (by rw [hrest₇ _ (by omega), y₆s1, List.length_map, hL]) fun l hl => ?_
    rw [List.length_map, ← hL] at hl
    rw [hptr₇ l hl]
    simp only [List.getElem_map, Function.comp_apply, diag_relabelObj_diagPair]
    have hb : DiagBlockAt y₇.mem (Bs + 8 * l) (π (Fin.natAdd n (vertexList A)[l]))
        (π (Fin.castAdd n (vertexList A)[l])) :=
      (hblk₅ l (by omega)).frame fun a ha₁ ha₂ => by rw [hrest₇ _ (by omega), hm₆ a (by omega)]
    exact hb.hfObjAt (by omega)
  have y₇cnode : y₇.regs cnode = F₃ := by
    rw [hy₇k cnode (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅cnode]
  have y₇two : y₇.regs two = 2 := by
    rw [hy₇k two (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅two]
  have y₇one : y₇.regs one = 1 := by
    rw [hy₇k one (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅one]
  have y₇sd : y₇.regs sdst = Sn + 2 := by
    rw [hy₇k sdst (by decide) (by decide) (by decide)]; subst hy₆; wram_simp; omega
  have y₇sn : y₇.regs snode = Sn := by
    rw [hy₇k snode (by decide) (by decide) (by decide)]; subst hy₆; wram_simp; omega
  have y₇j : y₇.regs j = L := by
    rw [hy₇k j (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅j]
  have y₇P : y₇.regs obPerm = P := by
    rw [hy₇k obPerm (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅P]
  have y₇Q : y₇.regs obQ = Q := by
    rw [hy₇k obQ (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅Q]
  have y₇cos : HFObjAt w y₇.mem F₃ (.coset (D.1 * π⁻¹) (D.2.map fun s => π * s * π⁻¹))
      (Sn + 2 + L) := by
    refine hfObjAt_mono_bound (hcos.mono_mem fun c hc => ?_) (by omega)
    rw [hrest₇ _ (by omega), hm₆ c (by omega)]
  have y₇low : ∀ c < f, y₇.mem c = x.mem c := fun c hc => by
    rw [hrest₇ _ (by omega), hm₆ c (by omega), y₅low c hc]
  have fT : Fits w (Sn + 2 + L + 4) := hfit.of_le (by omega)
  -- the outer tuple
  refine WP.of_execWithin hy₇ ?_
  wram_exec [y₇sd, y₇j, y₇two, y₇one, y₇sn, y₇cnode]
  refine ⟨by unfold timeOf; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; exact y₇low c hc,
    by wram_simp [y₇Q]; exact hQ.symm, by wram_simp [y₇P]; exact hP.symm⟩
  rw [diag_relabelObj_reqObj]
  refine diag_hfObjAt_pair (by wram_simp; omega) (by wram_simp) (by wram_simp) ?_ ?_
  · wram_simp
    refine hfObjAt_mono_bound (hset.mono_mem fun c hc => ?_) (by omega)
    sw19co_upd
  · wram_simp
    refine hfObjAt_mono_bound (y₇cos.mono_mem fun c hc => ?_) (by omega)
    sw19co_upd

end DiagObjW

/-- **The CL_Diag builder** (`ObjBuilder 1`): the relabeled object `(diag(A), Δρ)^π` of a request
of CL_Diag, by `DiagObjW`. -/
def diagObjBuilder : ObjBuilder 1 where
  rk := 52
  code := DiagObjW.program
  time := fun r => match r with
    | .diag n _ D => DiagObjW.timeOf n D.2.length
    | _ => 0
  alloc := fun r => match r with
    | .diag n _ D => DiagObjW.allocOf n D.2.length
    | _ => 0
  exec := fun {w} x {f} {r} {π} _ hr hf hq hπ hfit => by
    cases r with
    | diag n A D => exact DiagObjW.exec x hf hq hπ hfit
    | point N v D => simp [Req.rank] at hr
    | int N T D => simp [Req.rank] at hr
    | hyper N x D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr

end ShortestVectorLIP.WordRAM.SW19W
