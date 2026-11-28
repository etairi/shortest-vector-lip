import SingleExponentialLIP.Cost.AsmPhaseTimesElems
import SingleExponentialLIP.Cost.PolyB.Step4
import SingleExponentialLIP.Cost.PolyB.Step5Groups
import SingleExponentialLIP.Cost.PolyB.ShellCosets

/-!
# The phases of Lemma 18's assembly: closed forms in the size of the bounded data

The phase bounds of the final theorem (`FinalCompose2.compactLatticeIsomorphismTheorem_of_phases_poly`,
Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*)
are polynomial in the size `asmBdSize n n' b₀ B = 2^{n + n' + W + CD} (A + K + NG + NR + H + CG +
b₀ + 1)` of the data bounded by `B`. The bounds of the phase routines are explicit functions of the
fields of `B`, the dimensions, the entry height `b₀` of the Gram matrices and one further height `X`
(the heights after the pending maps); this file sets up the domain `AsmArgs` of such functions, its
size `AsmArgs.size` (the dimensions and ranks in the exponent), and the passage from `PolyB` in it to
`A (asmBdSize … + 1)^e` (`le_asmBdSize_of_polyB`). It also bounds the heights along the pending maps
at the uniform bounds of the final theorem (`keysHt_asmBd_add_one_le`). No numbered statement of the
paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `AsmArgs`, `AsmArgs.size`, the growth classes of the fields (`logB_n`, …, `polyB_X`), `argsOf`,
  `size_argsOf_add_one_le`.
* **`le_asmBdSize_of_polyB`**: a `PolyB` function of the arguments is at most
  `A (asmBdSize n n' b₀ B + 1)^e` whenever `X + 1 ≤ C (asmBdSize n n' b₀ B + 1)^E`.
* `PolyB` (`fun_prop`) lemmas for the element bounds of `Cost/AsmPhaseTimesBits.lean` and
  `Cost/AsmPhaseTimesElems.lean` (`vecAddBound_polyB`, …, `keySliceBound_polyB`).
* **`keysHt_asmBd_add_one_le`**: at the uniform bounds `B = asmBd cS cR n h₀`,
  `keysHt n u B.K + 1 ≤ 2^{E (n + 1)} (u + 1)` (`K = 2 ⌊log₂ n²⌋ + 2` pending maps), and
  `keysHt_asmBd_le_size`: for `u + 1 ≤ C (asmBdSize + 1)^D`,
  `keysHt n u B.K + 1 ≤ C (asmBdSize + 1)^{E + D}`.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm WordRAM.AsmBounds

/-! ### The domain of the phase bounds -/

/-- **The arguments of the phase bounds**: the dimensions `n`, `n'`, the fields of a uniform
bound `AsmBd`, the entry height `b₀` of the Gram matrices and one further height `X`. -/
structure AsmArgs where
  /-- The dimension of the source. -/
  n : ℕ
  /-- The dimension of the target. -/
  n' : ℕ
  /-- The label dimensions. -/
  W : ℕ
  /-- The counts of labels and points. -/
  A : ℕ
  /-- The number of pending maps. -/
  K : ℕ
  /-- The number of generators. -/
  NG : ℕ
  /-- The number of transversal elements. -/
  NR : ℕ
  /-- The heights. -/
  H : ℕ
  /-- The ranks of the cosets. -/
  CD : ℕ
  /-- The numbers of generators of the cosets. -/
  CG : ℕ
  /-- The entry height of the Gram matrices. -/
  b₀ : ℕ
  /-- A further height (the heights after the pending maps). -/
  X : ℕ

/-- **The size of the arguments**: `2^{n + n' + W + CD} (A + K + NG + NR + H + CG + b₀ + X + 1)`
(dimensions and ranks in the exponent, counts and heights as factors), the size of
`asmBdSize` with the further height `X`. -/
def AsmArgs.size (a : AsmArgs) : ℕ :=
  2 ^ (a.n + a.n' + a.W + a.CD) * (a.A + a.K + a.NG + a.NR + a.H + a.CG + a.b₀ + a.X + 1)

/-- `2^k ≤ a.size` for `k ≤ n + n' + W + CD`. -/
theorem AsmArgs.two_pow_le_size (a : AsmArgs) {k : ℕ} (hk : k ≤ a.n + a.n' + a.W + a.CD) :
    2 ^ k ≤ a.size := by
  unfold AsmArgs.size
  calc 2 ^ k ≤ 2 ^ (a.n + a.n' + a.W + a.CD) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Every count and height is at most `a.size`. -/
theorem AsmArgs.le_size (a : AsmArgs) {x : ℕ}
    (hx : x ≤ a.A + a.K + a.NG + a.NR + a.H + a.CG + a.b₀ + a.X) : x ≤ a.size := by
  unfold AsmArgs.size
  calc x ≤ a.A + a.K + a.NG + a.NR + a.H + a.CG + a.b₀ + a.X + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

/-- The source dimension is logarithmic in the size. -/
theorem logB_n : LogB AsmArgs.size (fun a => a.n) :=
  LogB.of_two_pow_le fun a => a.two_pow_le_size (by omega)

/-- The target dimension is logarithmic in the size. -/
theorem logB_n' : LogB AsmArgs.size (fun a => a.n') :=
  LogB.of_two_pow_le fun a => a.two_pow_le_size (by omega)

/-- The label dimension is logarithmic in the size. -/
theorem logB_W : LogB AsmArgs.size (fun a => a.W) :=
  LogB.of_two_pow_le fun a => a.two_pow_le_size (by omega)

/-- The coset ranks are logarithmic in the size. -/
theorem logB_CD : LogB AsmArgs.size (fun a => a.CD) :=
  LogB.of_two_pow_le fun a => a.two_pow_le_size (by omega)

/-- The counts of labels and points are polynomial in the size. -/
theorem polyB_A : PolyB AsmArgs.size (fun a => a.A) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The number of pending maps is polynomial in the size. -/
theorem polyB_K : PolyB AsmArgs.size (fun a => a.K) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The number of generators is polynomial in the size. -/
theorem polyB_NG : PolyB AsmArgs.size (fun a => a.NG) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The number of transversal elements is polynomial in the size. -/
theorem polyB_NR : PolyB AsmArgs.size (fun a => a.NR) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The heights are polynomial in the size. -/
theorem polyB_H : PolyB AsmArgs.size (fun a => a.H) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The numbers of coset generators are polynomial in the size. -/
theorem polyB_CG : PolyB AsmArgs.size (fun a => a.CG) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The entry height is polynomial in the size. -/
theorem polyB_b₀ : PolyB AsmArgs.size (fun a => a.b₀) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- The further height is polynomial in the size. -/
theorem polyB_X : PolyB AsmArgs.size (fun a => a.X) :=
  PolyB.of_le_size fun a => a.le_size (by omega)

/-- **The arguments at a uniform bound** `B`, the dimensions, the entry height `b₀` and the further
height `X`. -/
def argsOf (n n' b₀ : ℕ) (B : AsmBd) (X : ℕ) : AsmArgs :=
  ⟨n, n', B.W, B.A, B.K, B.NG, B.NR, B.H, B.CD, B.CG, b₀, X⟩

/-- **The size of the arguments at `B`** is at most the size of the data bounded by `B` times
`X + 1`: `(argsOf n n' b₀ B X).size + 1 ≤ (asmBdSize n n' b₀ B + 1) (X + 1)`. -/
theorem size_argsOf_add_one_le (n n' b₀ : ℕ) (B : AsmBd) (X : ℕ) :
    (argsOf n n' b₀ B X).size + 1 ≤
      (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1) * (X + 1) := by
  unfold AsmArgs.size argsOf SingleExponentialLIP.AsmBounds.asmBdSize
  dsimp only
  set P := 2 ^ (n + n' + B.W + B.CD)
  set S := B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have hS : 1 ≤ S := by omega
  have e : B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + X + 1 = S + X := by omega
  rw [e]
  have h₁ : P * (S + X) ≤ P * S * (X + 1) := by
    have : S + X ≤ S * (X + 1) := by nlinarith
    calc P * (S + X) ≤ P * (S * (X + 1)) := Nat.mul_le_mul_left _ this
      _ = P * S * (X + 1) := by ring
  nlinarith

/-- **A `PolyB` function of the arguments is polynomial in `asmBdSize`**: if
`X + 1 ≤ C (asmBdSize n n' b₀ B + 1)^E`, then `f (argsOf n n' b₀ B X) ≤ A (asmBdSize … + 1)^e`
with `A`, `e` depending only on `f`, `C`, `E`. -/
theorem le_asmBdSize_of_polyB {f : AsmArgs → ℕ} (hf : PolyB AsmArgs.size f) (C E : ℕ) :
    ∃ A e : ℕ, ∀ (n n' b₀ : ℕ) (B : AsmBd) (X : ℕ),
      X + 1 ≤ C * (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1) ^ E →
      f (argsOf n n' b₀ B X) ≤
        A * (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1) ^ e := by
  obtain ⟨A₀, e₀, hA⟩ := hf
  refine ⟨A₀ * (C + 1) ^ e₀, (E + 1) * e₀, fun n n' b₀ B X hX => ?_⟩
  set S := SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1 with hSdef
  have hS : 1 ≤ S := by omega
  have h₁ := size_argsOf_add_one_le n n' b₀ B X
  rw [← hSdef] at h₁
  have h₂ : (argsOf n n' b₀ B X).size + 1 ≤ (C + 1) * S ^ (E + 1) := by
    calc (argsOf n n' b₀ B X).size + 1 ≤ S * (X + 1) := h₁
      _ ≤ S * (C * S ^ E) := Nat.mul_le_mul_left _ hX
      _ ≤ (C + 1) * S ^ (E + 1) := by
          have : S * (C * S ^ E) = C * S ^ (E + 1) := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.le_succ C)
  calc f (argsOf n n' b₀ B X) ≤ A₀ * ((argsOf n n' b₀ B X).size + 1) ^ e₀ := hA _
    _ ≤ A₀ * ((C + 1) * S ^ (E + 1)) ^ e₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = A₀ * (C + 1) ^ e₀ * S ^ ((E + 1) * e₀) := by rw [mul_pow, ← pow_mul]; ring

/-! ### Growth of the element bounds -/

section Growth

variable {α : Type*} {sz : SizeFun α}

/-- `AsmBounds.asmCoordHt` is polynomial. -/
@[fun_prop]
theorem asmCoordHt_polyB' {d b : α → ℕ} (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => SingleExponentialLIP.AsmBounds.asmCoordHt (d x) (b x)) := by
  unfold SingleExponentialLIP.AsmBounds.asmCoordHt; fun_prop

/-- `AsmBounds.asmActHt` is polynomial. -/
@[fun_prop]
theorem asmActHt_polyB' {d h g : α → ℕ} (hd : PolyB sz d) (hh : PolyB sz h) (hg : PolyB sz g) :
    PolyB sz (fun x => SingleExponentialLIP.AsmBounds.asmActHt (d x) (h x) (g x)) := by
  unfold SingleExponentialLIP.AsmBounds.asmActHt; fun_prop

/-- `vecAddBound` is polynomial. -/
@[fun_prop]
theorem vecAddBound_polyB {k h : α → ℕ} (hk : PolyB sz k) (hh : PolyB sz h) :
    PolyB sz (fun x => vecAddBound (k x) (h x)) := by
  unfold vecAddBound; fun_prop

/-- `actListβ` is polynomial. -/
@[fun_prop]
theorem actListβ_polyB {n W H h : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W) (hH : PolyB sz H)
    (hh : PolyB sz h) : PolyB sz (fun x => actListβ (n x) (W x) (H x) (h x)) := by
  unfold actListβ; fun_prop

/-- `actListBound` is polynomial. -/
@[fun_prop]
theorem actListBound_polyB {n W N H h : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W)
    (hN : PolyB sz N) (hH : PolyB sz H) (hh : PolyB sz h) :
    PolyB sz (fun x => actListBound (n x) (W x) (N x) (H x) (h x)) := by
  unfold actListBound; fun_prop

/-- `linApplyBound` is polynomial. -/
@[fun_prop]
theorem linApplyBound_polyB {m m' W H h : α → ℕ} (hm : PolyB sz m) (hm' : PolyB sz m')
    (hW : PolyB sz W) (hH : PolyB sz H) (hh : PolyB sz h) :
    PolyB sz (fun x => linApplyBound (m x) (m' x) (W x) (H x) (h x)) := by
  unfold linApplyBound; fun_prop

/-- `linApplyHt` is polynomial. -/
@[fun_prop]
theorem linApplyHt_polyB {W h : α → ℕ} (hW : PolyB sz W) (hh : PolyB sz h) :
    PolyB sz (fun x => linApplyHt (W x) (h x)) := by
  unfold linApplyHt; fun_prop

/-- `keyBound` is polynomial. -/
@[fun_prop]
theorem keyBound_polyB {n W u : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W) (hu : PolyB sz u) :
    PolyB sz (fun x => keyBound (n x) (W x) (u x)) := by
  unfold keyBound; fun_prop

/-- `keysTimeBound` is polynomial. -/
@[fun_prop]
theorem keysTimeBound_polyB {n W K X : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W)
    (hK : PolyB sz K) (hX : PolyB sz X) :
    PolyB sz (fun x => keysTimeBound (n x) (W x) (K x) (X x)) := by
  unfold keysTimeBound; fun_prop

/-- `pieceGetBound` is polynomial. -/
@[fun_prop]
theorem pieceGetBound_polyB {k N h : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N)
    (hh : PolyB sz h) : PolyB sz (fun x => pieceGetBound (k x) (N x) (h x)) := by
  unfold pieceGetBound; fun_prop

/-- `pairGetBound` is polynomial. -/
@[fun_prop]
theorem pairGetBound_polyB {k l N h : α → ℕ} (hk : PolyB sz k) (hl : PolyB sz l)
    (hN : PolyB sz N) (hh : PolyB sz h) :
    PolyB sz (fun x => pairGetBound (k x) (l x) (N x) (h x)) := by
  unfold pairGetBound; fun_prop

/-- `tgtBound` is polynomial. -/
@[fun_prop]
theorem tgtBound_polyB {n n' W N X : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hW : PolyB sz W) (hN : PolyB sz N) (hX : PolyB sz X) :
    PolyB sz (fun x => tgtBound (n x) (n' x) (W x) (N x) (X x)) := by
  unfold tgtBound; fun_prop

/-- `pairTabBound` is polynomial. -/
@[fun_prop]
theorem pairTabBound_polyB {n n' W N X : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hW : PolyB sz W) (hN : PolyB sz N) (hX : PolyB sz X) :
    PolyB sz (fun x => pairTabBound (n x) (n' x) (W x) (N x) (X x)) := by
  unfold pairTabBound; fun_prop

/-- `eqSndBound` is polynomial. -/
@[fun_prop]
theorem eqSndBound_polyB {k h : α → ℕ} (hk : PolyB sz k) (hh : PolyB sz h) :
    PolyB sz (fun x => eqSndBound (k x) (h x)) := by
  unfold eqSndBound; fun_prop

/-- `keySliceBound` is polynomial. -/
@[fun_prop]
theorem keySliceBound_polyB {k N h : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N)
    (hh : PolyB sz h) : PolyB sz (fun x => keySliceBound (k x) (N x) (h x)) := by
  unfold keySliceBound; fun_prop

end Growth

/-! ### The heights along the pending maps at the uniform bounds -/

/-- `2^{n + 1} ≤ asmBdSize n n' b₀ B` when the coset ranks are `n + 1` (as in `asmBd`). -/
theorem two_pow_succ_le_asmBdSize {n n' b₀ : ℕ} {B : AsmBd} (hCD : B.CD = n + 1) :
    2 ^ (n + 1) ≤ SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B := by
  unfold SingleExponentialLIP.AsmBounds.asmBdSize
  calc 2 ^ (n + 1) ≤ 2 ^ (n + n' + B.W + B.CD) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

/-- The heights of `B` are at most `asmBdSize n n' b₀ B`. -/
theorem H_le_asmBdSize (n n' b₀ : ℕ) (B : AsmBd) :
    B.H ≤ SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B := by
  unfold SingleExponentialLIP.AsmBounds.asmBdSize
  calc B.H ≤ B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

/-- The entry height `b₀` is at most `asmBdSize n n' b₀ B`. -/
theorem b₀_le_asmBdSize (n n' b₀ : ℕ) (B : AsmBd) :
    b₀ ≤ SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B := by
  unfold SingleExponentialLIP.AsmBounds.asmBdSize
  calc b₀ ≤ B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

/-- The dimension `n` is at most `asmBdSize n n' b₀ B`. -/
theorem n_le_asmBdSize (n n' b₀ : ℕ) (B : AsmBd) :
    n ≤ SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B := by
  unfold SingleExponentialLIP.AsmBounds.asmBdSize
  calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (n + n' + B.W + B.CD) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

/-- **The heights along the pending maps at the uniform bounds of the final theorem**: there is
`E` with `keysHt n u (asmBd cS cR n h₀).K + 1 ≤ 2^{E (n + 1)} (u + 1)` for all `cS`, `cR`, `n`, `h₀`,
`u` (`K = 2 ⌊log₂ n²⌋ + 2`, `keyHt_pow_le_closed`). -/
theorem keysHt_asmBd_add_one_le :
    ∃ E : ℕ, ∀ (cS cR n h₀ u : ℕ),
      keysHt n u (SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀).K + 1 ≤
        2 ^ (E * (n + 1)) * (u + 1) := by
  obtain ⟨E, hE⟩ := keyHt_pow_le_closed
  refine ⟨E, fun cS cR n h₀ u => ?_⟩
  have h₁ := keysHt_add_one_le n u (SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀).K
  have h₂ : (SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀).K =
      2 * SingleExponentialLIP.AsmBounds.asmDepth n + 2 := rfl
  rw [h₂] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ (hE n))

/-- **The heights along the pending maps in the size of the bounded data**: for
`u + 1 ≤ C (asmBdSize + 1)^D` at `B = asmBd cS cR n h₀`,
`keysHt n u B.K + 1 ≤ C (asmBdSize + 1)^{E + D}` with `E` from `keysHt_asmBd_add_one_le`. -/
theorem keysHt_asmBd_le_size :
    ∃ E : ℕ, ∀ (cS cR n h₀ n' b₀ u C D : ℕ),
      u + 1 ≤ C * (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀
        (SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀) + 1) ^ D →
      keysHt n u (SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀).K + 1 ≤
        C * (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀
          (SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀) + 1) ^ (E + D) := by
  obtain ⟨E, hE⟩ := keysHt_asmBd_add_one_le
  refine ⟨E, fun cS cR n h₀ n' b₀ u C D hu => ?_⟩
  set B := SingleExponentialLIP.AsmBounds.asmBd cS cR n h₀ with hB
  set S := SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1 with hS
  have h₁ := hE cS cR n h₀ u
  rw [← hB] at h₁
  have h₂ : 2 ^ (n + 1) ≤ S := (two_pow_succ_le_asmBdSize (n' := n') (b₀ := b₀)
    (B := B) rfl).trans (Nat.le_succ _)
  have h₃ : 2 ^ (E * (n + 1)) ≤ S ^ E := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h₂ E
  calc keysHt n u B.K + 1 ≤ 2 ^ (E * (n + 1)) * (u + 1) := h₁
    _ ≤ S ^ E * (C * S ^ D) := Nat.mul_le_mul h₃ hu
    _ = C * S ^ (E + D) := by rw [pow_add]; ring

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
