import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5
import SingleExponentialLIP.WordRAM.Groups.AltFactors3
import SingleExponentialLIP.Algorithm.Lemma10F

/-!
# Lemma 10's assembly on the word RAM: products of transversals and the action `ρ`

Two pieces of the assembly of Lemma 10 (*A faithful permutation action of small degree*,
`Algorithm/Lemma10F.lean`) that do not need the pair stabilizer, as word-RAM (Level W) code
refining the Level-F functions exactly:

* **`ProdTransW`** (101 registers; `MulRowW` in the bank `0, …, 83`): the products
  `prodTransversal T₁ T₂ = T₁.flatMap fun t₁ => T₂.map (t₁ * ·)` (`Algorithm/PairStabilizer.lean`)
  of two lists of matrix pairs (`GLPairListAt`), one row of products per entry of `T₁` (`MulRowW`,
  through `GLMulW`), stored into pointer cells reserved and filled with the sentinel first (as in
  `TransLevelW`); Level F `getElem_prodTransversal`.
  `time n₁ n₂ d L = 4 n₁ n₂ + n₁ (MulRowW.time n₂ d L + 22) + 40`,
  `alloc n₁ n₂ d L = 1 + n₁ n₂ + n₁ MulRowW.alloc n₂ d L`.
* **`RestrictPermW`** (15 registers): `Lemma10.restrictPerm l hl σ` for a duplicate-free word array
  `l` of points and `σ` (`PermAt`): a position table, the test that `σ` maps every listed point
  into the list (`restrict_forall_iff`: this is equivalent to invariance), and the positions
  `l.idxOf (σ l[k])` or the identity (`restrictPerm_val`). `time N m = 5 N + 33 m + 40`,
  `alloc N m = N + 1 + m`.
* **`IbIdxW`** (`32 + (96 + bk CM CQ)` registers; `AltFactorsW.altIdx` in the bank `32 + j`): the
  indices `I_B = Lemma10.ibIdx OM OQ Ts gR` as a word array, as the indices of degree `0` in the
  table of `altDeg` (`ibIdx_map_val`, `not_isAltNat_iff`: a passing index has degree at least `7`).
  `time = altIdxTime CM CQ N k L + 10 k + 30`, `alloc = altIdxAlloc CM CQ N k L + k`.
* **`RhoW`** (`32 + (32 + (96 + bk CM CQ))` registers; the routines in the bank `32 + j`): the
  action `ρ g = omegaPerm OM OQ Ts gR (permOf3 g)` on `Ω = Ω_A ⊔ I_B`: `PermOf3W` (`h = permOf3 g`),
  `AltFactors3W.acCode` (`altActionF`, `ac_exec`), `AltFactorsW.factorPerm` (`factorPermF`,
  `factorPerm_exec`), `RestrictPermW` (`ibPerm`) and `SumPermW` (`sumPerm`), with `I_B` as an input
  word array (computed once by `IbIdxW`). The corollaries `rhoCore_exec` and `rhoF_exec` are the
  instances `Ts = factorsF P16 O15 O11 O6 S`, `gR = radicalPerms P16 S`. Costs `time = timeA +
  timeB`, `alloc = allocA + allocB` (the component bounds, with `|Ω_A| ≤ |Ts| · qBound CQ (3^d) L`,
  `altTotal_le` from `altSum_le`, and `|I_B| ≤ |Ts|`, `length_ibIdx_le`).

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md` (nothing below the initial
frontier is written, every cell read is written first) and have `exec` and `exec_rename`. Hazard:
cited codes are called only inside `acCode`, `factorPerm` and `altIdx`, which handle it themselves;
the glue code writes no memory, and the arrays of `IbIdxW`, `RestrictPermW`, `SumPermW` are
allocated after the calls. No numbered result of the paper is proved here; the correctness of the
outputs is `lemma10F_spec` (Level F).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RemoveRadicalW

/-! ### Level F: the entries of a product of transversals -/

section ProdF

open Algorithm Algorithm.PairStabilizer

/-- The entries of `prodTransversal T₁ T₂`: the entry `e |T₂| + j` is `T₁[e] * T₂[j]`. -/
theorem getElem_prodTransversal {Γ : Type*} [Group Γ] (T₁ T₂ : List Γ) {e j : ℕ}
    (he : e < T₁.length) (hj : j < T₂.length) :
    ∃ h, (prodTransversal T₁ T₂)[e * T₂.length + j]'h = T₁[e] * T₂[j] := by
  have hl : ∀ x ∈ T₁, ((fun t₁ : Γ => T₂.map fun t₂ => t₁ * t₂) x).length = T₂.length :=
    fun x _ => List.length_map _
  have hlen : (prodTransversal T₁ T₂).length = T₁.length * T₂.length :=
    length_prodTransversal T₁ T₂
  have hi : e * T₂.length + j < (prodTransversal T₁ T₂).length := by
    rw [hlen]
    have : (e + 1) * T₂.length ≤ T₁.length * T₂.length := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨h₁, h₂, e₁⟩ := RadicalRemovalW.RadicalF.getElem_flatMap_const T₁ hl _ hi
  have hd : (e * T₂.length + j) / T₂.length = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (e * T₂.length + j) % T₂.length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  refine ⟨hi, ?_⟩
  unfold prodTransversal
  rw [e₁]
  simp only [hd, hm, List.getElem_map]

end ProdF

/-! ### `ProdTransW`: the products of two transversals -/

namespace ProdTransW

open Algorithm Algorithm.PairStabilizer TupleTransporterW RadicalRemovalW

/-- Bank register `MulRowW.pv`. -/
abbrev mPv : Fin 101 := 74
/-- Bank register `MulRowW.pl`. -/
abbrev mPl : Fin 101 := 75
/-- Bank register `MulRowW.beta`. -/
abbrev mBeta : Fin 101 := 76
/-- Bank register `MulRowW.frontier`. -/
abbrev mFr : Fin 101 := 77
/-- Bank register `MulRowW.base`. -/
abbrev mBase : Fin 101 := 78
/-- Bank register `MulRowW.n2`. -/
abbrev mN2 : Fin 101 := 79
/-- Input: the first transversal `T₁` (`GLPairListAt`; preserved). -/
abbrev p1 : Fin 101 := 84
/-- Input: the second transversal `T₂` (`GLPairListAt`; preserved). -/
abbrev p2 : Fin 101 := 85
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 101 := 86
/-- The frontier. -/
abbrev frontier : Fin 101 := 87
/-- Output: the list of products (`GLPairListAt`), the initial frontier. -/
abbrev res : Fin 101 := 88
/-- `|T₁|`. -/
abbrev n1 : Fin 101 := 89
/-- `|T₂|`. -/
abbrev n2 : Fin 101 := 90
/-- The first pointer cell of the result. -/
abbrev out1 : Fin 101 := 91
/-- Loop index over `T₁`. -/
abbrev ee : Fin 101 := 92
/-- The record of the current entry of `T₁`. -/
abbrev v : Fin 101 := 93
/-- Scratch. -/
abbrev t : Fin 101 := 94
/-- Scratch. -/
abbrev a : Fin 101 := 95
/-- Constant one. -/
abbrev one : Fin 101 := 96
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 101 := 97
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin 101 := 98
/-- The end of the reserved cells. -/
abbrev lim : Fin 101 := 99
/-- The first cell of the current row. -/
abbrev base : Fin 101 := 100

/-- Fill the cell `fl` with the sentinel. -/
def fillBody : Code .standard 101 := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop : Code .standard 101 := .loop (.lt fl lim) fillBody

/-- The sentinel and the output list (its length, and its pointer cells filled with the
sentinel). -/
def setup : Code .standard 101 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one;
  n1 ← *p1; n2 ← *p2; t ← n1 * n2; res ← frontier; *res ← t; out1 ← res + one;
  lim ← out1 + t; frontier ← lim; fl ← out1; ⟪fillLoop⟫; ee ← #0 ]

/-- One entry `t₁` of `T₁`: the row of its products with `T₂` (`MulRowW`). -/
def entry : Code .standard 101 := ram[
  a ← p1 + one; a ← a + ee; v ← *a; base ← ee * n2; base ← out1 + base;
  mPv ← v; mPl ← p2; mBeta ← beta; mFr ← frontier; mBase ← base; mN2 ← n2;
  ⟪MulRowW.program.rename (natBank (by norm_num))⟫; frontier ← mFr; ee ← ee + one ]

/-- All entries of `T₁`. -/
def loop : Code .standard 101 := .loop (.lt ee n1) entry

/-- **The products of two transversals** (refines `prodTransversal T₁ T₂` exactly, on matrix
pairs). -/
def program : Code .standard 101 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound of one entry, for `n` elements of `T₂`, dimension `d` and digit bound
`L`. -/
def entryTime (n d L : ℕ) : ℕ := MulRowW.time n d L + 20

/-- **The instruction bound** for `|T₁| = n₁`, `|T₂| = n₂`, dimension `d` and digit bound `L`. -/
def time (n₁ n₂ d L : ℕ) : ℕ := 4 * (n₁ * n₂) + n₁ * (entryTime n₂ d L + 2) + 40

/-- **The cells allocated.** -/
def alloc (n₁ n₂ d L : ℕ) : ℕ := 1 + n₁ * n₂ + n₁ * MulRowW.alloc n₂ d L

/-- **The state after the setup** from `x` (initial frontier `f`). -/
structure SetupPost (w : ℕ) (x : Data 101) {d : ℕ} (T₁ T₂ : List (GL (Fin d) ℤ)) (f : ℕ)
    (y : Data 101) : Prop where
  keep : ∀ i : Fin 101, 84 ≤ i.val → i.val ≤ 86 → y.regs i = x.regs i
  res_eq : y.regs res = f
  n1_eq : y.regs n1 = T₁.length
  n2_eq : y.regs n2 = T₂.length
  out1_eq : y.regs out1 = f + 1
  fr_eq : y.regs frontier = f + 1 + T₁.length * T₂.length
  one_eq : y.regs one = 1
  ee_eq : y.regs ee = 0
  len : y.mem f = T₁.length * T₂.length
  sent : ∀ j < T₁.length * T₂.length, y.mem (f + 1 + j) = 2 ^ w - 1
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 101) {d f : ℕ}
    {T₁ T₂ : List (GL (Fin d) ℤ)} (hf : x.regs frontier = f)
    (hT₁ : GLPairListAt w x.mem (x.regs p1) T₁ f) (hT₂ : GLPairListAt w x.mem (x.regs p2) T₂ f)
    (hfit : Fits w (f + 1 + T₁.length * T₂.length)) :
    ∃ y, ExecWithin w setup x y (4 * (T₁.length * T₂.length) + 25) ∧
      SetupPost w x T₁ T₂ f y := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := fits_one (by omega)
  have fw : Fits w w := fits_self w
  have hT₁f := hT₁.1
  have hT₂f := hT₂.1
  have hn1 : x.mem (x.regs p1) = T₁.length := hT₁.2.1
  have hn2 : x.mem (x.regs p2) = T₂.length := hT₂.2.1
  set T := T₁.length * T₂.length with hT
  have fR : Fits w (f + 1 + T) := hfit
  have fR1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fT : Fits w T := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hn1, hn2, hf]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update x.mem f T := by subst hy₂; rfl
  have hy₂fl : y₂.regs fl = f + 1 := by subst hy₂; wram_simp
  obtain ⟨y₃, hy₃, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := f + 1 + T) (T := 2)
    (fun c y => f + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = f + 1 + T ∧
      y.regs one = 1 ∧ (∀ e, f + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < f + 1 ∨ c ≤ e) → y.mem e = y₂.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₂.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₂fl]; omega)
    (by
      rw [hy₂fl]
      refine ⟨le_rfl, by subst hy₂; wram_simp, by subst hy₂; wram_simp [hT],
        by subst hy₂; wram_simp, fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₂fl] at hy₃
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  have r₃ : ∀ q : Fin 101, q ≠ fl → q ≠ ee → y₃.regs q = y₂.regs q := fun q h₁ _ => gregs q h₁
  refine ⟨fun i hi₁ hi₂ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_,
    fun j hj => ?_, fun c hc => ?_⟩
  · have n₁ : i ≠ fl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ ee := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [r₃ i n₁ n₂]
    subst hy₂
    have n₃ : i ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : i ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : i ≠ vv := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : i ≠ n1 := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : i ≠ n2 := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : i ≠ out1 := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : i ≠ lim := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  · wram_simp; rw [r₃ res (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n1 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n2 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ out1 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ frontier (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp [g₃]
  · wram_simp
    rw [gmem f (Or.inl (by omega)), em₂, Function.update_self]
  · wram_simp
    exact gsent _ (by omega) (by omega)
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega)]

/-- **The invariant of the loop** after `e` entries of `T₁`, from the state `y₀` after the setup
(memory `m₀` below `RES + 1`, the output list at `RES`, its end `LIM`). -/
structure EntInv (w : ℕ) {d : ℕ} (T₁ T₂ : List (GL (Fin d) ℤ)) (m₀ : ℕ → ℕ) (RES LIM A : ℕ)
    (y₀ : Data 101) (e : ℕ) (y : Data 101) : Prop where
  keep : ∀ i : Fin 101, 84 ≤ i.val → i ≠ t → i ≠ a → i ≠ v → i ≠ base → i ≠ frontier →
    i ≠ ee → y.regs i = y₀.regs i
  ee_eq : y.regs ee = e
  e_le : e ≤ T₁.length
  lo : LIM ≤ y.regs frontier
  hi : y.regs frontier ≤ LIM + e * A
  mem_lo : ∀ c < RES + 1, y.mem c = m₀ c
  recs : ∀ j (hj : j < (prodTransversal T₁ T₂).length), j < e * T₂.length →
    GLPairAt w y.mem (y.mem (RES + 1 + j)) (prodTransversal T₁ T₂)[j] (y.regs frontier)
  sent : ∀ j, e * T₂.length ≤ j → j < T₁.length * T₂.length → y.mem (RES + 1 + j) = 2 ^ w - 1

set_option maxHeartbeats 8000000 in
/-- **One entry of `T₁`.** -/
theorem entry_step {w : ℕ} (hw : 2 ≤ w) {d L RES P1 P2 : ℕ} {T₁ T₂ : List (GL (Fin d) ℤ)}
    {m₀ : ℕ → ℕ} {y₀ : Data 101}
    (hp1 : y₀.regs p1 = P1) (hp2 : y₀.regs p2 = P2) (hbeta : y₀.regs beta = radix w)
    (hn2 : y₀.regs n2 = T₂.length) (hout1 : y₀.regs out1 = RES + 1) (hone : y₀.regs one = 1)
    (hT₁ : GLPairListAt w m₀ P1 T₁ RES) (hT₂ : GLPairListAt w m₀ P2 T₂ RES)
    (hL₁ : ∀ t ∈ T₁, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hL₂ : ∀ t ∈ T₂, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (RES + 1 + T₁.length * T₂.length +
      T₁.length * MulRowW.alloc T₂.length d L))
    (y : Data 101)
    (hy : EntInv w T₁ T₂ m₀ RES (RES + 1 + T₁.length * T₂.length)
      (MulRowW.alloc T₂.length d L) y₀ (y.regs ee) y)
    (hlt : y.regs ee < T₁.length) :
    ∃ z, ExecWithin w entry y z (entryTime T₂.length d L) ∧
      EntInv w T₁ T₂ m₀ RES (RES + 1 + T₁.length * T₂.length) (MulRowW.alloc T₂.length d L) y₀
        (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨LIM, hLIM⟩ : ∃ v, v = RES + 1 + T₁.length * T₂.length := ⟨_, rfl⟩
  rw [← hLIM] at hy hfit ⊢
  have kp := hy.keep
  have yp1 : y.regs p1 = P1 := by
    rw [kp p1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hp1]
  have yp2 : y.regs p2 = P2 := by
    rw [kp p2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hp2]
  have ybeta : y.regs beta = radix w := by
    rw [kp beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  have yn2 : y.regs n2 = T₂.length := by
    rw [kp n2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hn2]
  have yout1 : y.regs out1 = RES + 1 := by
    rw [kp out1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hout1]
  have yone : y.regs one = 1 := by
    rw [kp one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have hT₁f := hT₁.1
  have hT₂f := hT₂.1
  have hrec := hT₁.2.2 e hlt
  obtain ⟨V, hV⟩ : ∃ v, m₀ (P1 + 1 + e) = v := ⟨_, rfl⟩
  have hrecV : GLPairAt w m₀ V T₁[e] RES := by rw [← hV]; exact hrec
  have hmV : y.mem (P1 + 1 + e) = V := by rw [hy.mem_lo _ (by omega), hV]
  have heA : (e + 1) * MulRowW.alloc T₂.length d L ≤ T₁.length * MulRowW.alloc T₂.length d L :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : (e + 1) * MulRowW.alloc T₂.length d L =
      e * MulRowW.alloc T₂.length d L + MulRowW.alloc T₂.length d L := by ring
  have hen2 : (e + 1) * T₂.length ≤ T₁.length * T₂.length := Nat.mul_le_mul_right _ hlt
  have hexp2 : (e + 1) * T₂.length = e * T₂.length + T₂.length := by ring
  have f₁ : Fits w (P1 + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (P1 + 1 + e) := hfit.of_le (by omega)
  have f₆ : Fits w (e * T₂.length) := hfit.of_le (by omega)
  have f₇ : Fits w (RES + 1 + e * T₂.length) := hfit.of_le (by omega)
  unfold entry
  wram_exec [he, yp1, yone, hmV, yn2, yout1, yp2, ybeta, hF]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 101, 84 ≤ r.val → r ≠ a → r ≠ v → r ≠ base → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ mPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ mPl := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ mFr := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ mBase := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ mN2 := Fin.ne_of_val_ne (by simp; omega)
    subst hy₃
    wram_simp
  have hLv : ∀ r c, digitLen w (T₁[e].1 r c).natAbs ≤ L ∧
      digitLen w (T₁[e]⁻¹.1 r c).natAbs ≤ L := hL₁ _ (List.getElem_mem hlt)
  have hV₃ : GLPairAt w y₃.mem V T₁[e] F := by
    refine (hrecV.mono_mem fun c hc => ?_).mono (by omega)
    rw [em₃, hy.mem_lo c (by omega)]
  have hT₂₃ : GLPairListAt w y₃.mem P2 T₂ F := by
    refine (hT₂.mono_mem fun c hc => ?_).mono (by omega)
    rw [em₃, hy.mem_lo c (by omega)]
  have hsent₃ : ∀ j < T₂.length, y₃.mem (RES + 1 + e * T₂.length + j) = 2 ^ w - 1 := by
    intro j hj
    rw [em₃, show RES + 1 + e * T₂.length + j = RES + 1 + (e * T₂.length + j) by omega]
    exact hy.sent _ (by omega) (by omega)
  wram_call (MulRowW.exec hw (y₃.comap (natBank (k := 84) (n := 101) (by norm_num)))
      (d := d) (L := L) (f := F) (B := RES + 1 + e * T₂.length) (v := T₁[e]) (Lp := T₂)
      (by show y₃.regs mFr = F; subst hy₃; wram_simp)
      (by show y₃.regs mBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs mBase = RES + 1 + e * T₂.length; subst hy₃; wram_simp)
      (by show y₃.regs mN2 = T₂.length; subst hy₃; wram_simp)
      (by show GLPairAt w y₃.mem (y₃.regs mPv) _ F
          rw [show y₃.regs mPv = V by subst hy₃; wram_simp]; exact hV₃)
      (by show GLPairListAt w y₃.mem (y₃.regs mPl) T₂ F
          rw [show y₃.regs mPl = P2 by subst hy₃; wram_simp]; exact hT₂₃)
      (by omega) hsent₃ hLv hL₂ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hrow₄, hlo₄, hhi₄, hns₄, hout₄, -, -, -, -, -⟩,
      hframe₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs mFr = v := ⟨_, rfl⟩
  have hrow₄' : ∀ j (hj : j < T₂.length), GLPairAt w y₄.mem (y₄.mem (RES + 1 + e * T₂.length + j))
      (T₁[e] * T₂[j]) F₄ := by rw [← hF₄]; exact hrow₄
  have hlo₄' : F ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F + MulRowW.alloc T₂.length d L := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin 101, 84 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r (natBank_ne _ (by omega))
  have y₄ee : y₄.regs ee = e := by
    rw [k₄ ee (by decide), g₃ ee (by decide) (by decide) (by decide) (by decide), he]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide), g₃ one (by decide) (by decide) (by decide) (by decide), yone]
  have f₈ : Fits w (e + 1) := hfit.of_le (by omega)
  have fF₄ : Fits w F₄ := hfit.of_le (by omega)
  wram_exec [hF₄, y₄ee, y₄one]
  have hlen := length_prodTransversal T₁ T₂
  refine ⟨by unfold entryTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp,
    by omega, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun j hj hje => ?_,
    fun j hj₁ hj₂ => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₄ i hi, g₃ i hi h₂ h₃ h₄]
    exact kp i hi h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp
    rw [hout₄ c (by omega) (Or.inl (by omega)), em₃]
    exact hy.mem_lo c hc
  · wram_simp
    rcases Nat.lt_or_ge j (e * T₂.length) with hj' | hj'
    · -- an earlier row
      have hc : y₄.mem (RES + 1 + j) = y.mem (RES + 1 + j) := by
        rw [hout₄ _ (by omega) (Or.inl (by omega)), em₃]
      rw [hc]
      have h₀ := hy.recs j hj hj'
      rw [hF] at h₀
      have h₁ : GLPairAt w y₃.mem (y.mem (RES + 1 + j)) (prodTransversal T₁ T₂)[j] F :=
        h₀.mono_mem fun c hc => by rw [em₃]
      exact (GLPairAt.keep_sent hw (hfit.of_le (by omega)) h₁ le_rfl hns₄).mono hlo₄'
    · -- the new row
      obtain ⟨j', rfl⟩ : ∃ j', j = e * T₂.length + j' := ⟨j - e * T₂.length, by omega⟩
      have hj'' : j' < T₂.length := by omega
      obtain ⟨hidx, hget⟩ := getElem_prodTransversal T₁ T₂ hlt hj''
      rw [show RES + 1 + (e * T₂.length + j') = RES + 1 + e * T₂.length + j' by omega, hget]
      exact hrow₄' j' hj''
  · wram_simp
    rw [hout₄ _ (by omega) (Or.inr (by omega)), em₃]
    exact hy.sent j (by omega) hj₂

set_option maxHeartbeats 4000000 in
/-- **The products of two transversals** (refines `prodTransversal T₁ T₂` of
`Algorithm/PairStabilizer.lean` exactly). For `w ≥ 2`, the radix in `beta`, lists `T₁` at `p1`
and `T₂` at `p2` (`GLPairListAt`: matrices with inverses) below the frontier `f`, a digit bound `L`
for the entries of the elements of both lists and their inverses, and `f + alloc |T₁| |T₂| d L`
fitting a word, the program writes the list `prodTransversal T₁ T₂` of the products `t₁ t₂`
(`GLPairListAt`, the products by `MulRowW`) at `f`, within `time |T₁| |T₂| d L` instructions. The
pointer cells of the result are filled with the sentinel first and each is written once. Memory
below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 101) {d L f : ℕ} {T₁ T₂ : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hT₁ : GLPairListAt w x.mem (x.regs p1) T₁ f) (hT₂ : GLPairListAt w x.mem (x.regs p2) T₂ f)
    (hL₁ : ∀ t ∈ T₁, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hL₂ : ∀ t ∈ T₂, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc T₁.length T₂.length d L)) :
    ∃ y, ExecWithin w program x y (time T₁.length T₂.length d L) ∧ y.regs res = f ∧
      GLPairListAt w y.mem f (prodTransversal T₁ T₂) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc T₁.length T₂.length d L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs p1 = x.regs p1 ∧ y.regs p2 = x.regs p2 ∧
      y.regs beta = radix w := by
  have hal : alloc T₁.length T₂.length d L = 1 + T₁.length * T₂.length +
      T₁.length * MulRowW.alloc T₂.length d L := rfl
  obtain ⟨y₀, hy₀, hS⟩ := setup_exec hw x hf hT₁ hT₂ (hfit.of_le (by omega))
  have hk : ∀ i : Fin 101, 84 ≤ i.val → i.val ≤ 86 → y₀.regs i = x.regs i := hS.keep
  have hT₁₀ : GLPairListAt w y₀.mem (x.regs p1) T₁ f := hT₁.mono_mem hS.mem_lt
  have hT₂₀ : GLPairListAt w y₀.mem (x.regs p2) T₂ f := hT₂.mono_mem hS.mem_lt
  have hI₀ : EntInv w T₁ T₂ y₀.mem f (f + 1 + T₁.length * T₂.length)
      (MulRowW.alloc T₂.length d L) y₀ (y₀.regs ee) y₀ := by
    rw [hS.ee_eq]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, hS.ee_eq, Nat.zero_le _, by rw [hS.fr_eq],
      by rw [hS.fr_eq]; omega, fun _ _ => rfl, fun j _ hj => absurd hj (by simp),
      fun j _ hj => hS.sent j hj⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := ee) (limit := n1)
    (body := entry) (N := T₁.length) (T := entryTime T₂.length d L)
    (EntInv w T₁ T₂ y₀.mem f (f + 1 + T₁.length * T₂.length) (MulRowW.alloc T₂.length d L) y₀)
    (fun y hy => by
      rw [hy.keep n1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hS.n1_eq])
    (fun y hy hlt => entry_step hw (hk p1 (by decide) (by decide))
      (hk p2 (by decide) (by decide)) (by rw [hk beta (by decide) (by decide), hbeta])
      hS.n2_eq hS.out1_eq hS.one_eq (hT₁₀.mono (by omega)) (hT₂₀.mono (by omega)) hL₁ hL₂
      (hfit.of_le (by omega)) y hy hlt)
    (by rw [hS.ee_eq]; exact Nat.zero_le _) hI₀
  rw [hS.ee_eq, Nat.sub_zero] at hy₁
  have kp := hI₁.keep
  have hlen := length_prodTransversal T₁ T₂
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.of_execWithin hy₁ ?_
  have y₁res : y₁.regs res = f := by
    rw [kp res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hS.res_eq]
  refine ⟨by unfold time; omega, y₁res, ⟨?_, ?_, fun j hj => ?_⟩, ?_, fun c hc => ?_, ?_, ?_,
    ?_⟩
  · rw [hlen]; have := hI₁.lo; omega
  · rw [hI₁.mem_lo f (by omega), hS.len, hlen]
  · exact hI₁.recs j hj (by rw [hlen] at hj; exact hj)
  · have := hI₁.hi; omega
  · rw [hI₁.mem_lo c (by omega), hS.mem_lt c hc]
  · rw [kp p1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk p1 (by decide) (by decide)]
  · rw [kp p2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk p2 (by decide) (by decide)]
  · rw [kp beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk beta (by decide) (by decide), hbeta]

/-- **The products of two transversals on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 101 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d L f : ℕ} {T₁ T₂ : List (GL (Fin d) ℤ)}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hT₁ : GLPairListAt w x.mem (x.regs (gr p1)) T₁ f)
    (hT₂ : GLPairListAt w x.mem (x.regs (gr p2)) T₂ f)
    (hL₁ : ∀ t ∈ T₁, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hL₂ : ∀ t ∈ T₂, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc T₁.length T₂.length d L)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time T₁.length T₂.length d L) ∧
      y.regs (gr res) = f ∧
      GLPairListAt w y.mem f (prodTransversal T₁ T₂) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc T₁.length T₂.length d L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr p1) = x.regs (gr p1) ∧
      y.regs (gr p2) = x.regs (gr p2) ∧ y.regs (gr beta) = radix w ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hbeta hT₁ hT₂ hL₁ hL₂ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ProdTransW

/-! ### Level F: `restrictPerm` by positions -/

section RestrictF

open Algorithm

variable {n : ℕ}

/-- A permutation preserves a list of points exactly when it maps every listed point into the
list (it is injective and the list is finite). -/
theorem restrict_forall_iff (l : List (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (∀ x, σ x ∈ l ↔ x ∈ l) ↔ ∀ k (hk : k < l.length), σ l[k] ∈ l := by
  constructor
  · intro h k hk
    exact (h _).2 (List.getElem_mem hk)
  · intro h
    have hmaps : ∀ x ∈ l, σ x ∈ l := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact h k hk
    have himg : l.toFinset.image σ = l.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact List.mem_toFinset.2 (hmaps x (List.mem_toFinset.1 hx))
      · rw [Finset.card_image_of_injective _ σ.injective]
    intro x
    constructor
    · intro hx
      have hm : σ x ∈ l.toFinset.image σ := by rw [himg]; exact List.mem_toFinset.2 hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hm
      rw [σ.injective hyx] at hy
      exact List.mem_toFinset.1 hy
    · exact hmaps x

/-- **`restrictPerm` by positions**: the position of `σ (l.get k)` in `l` if `σ` maps every listed
point into the list, and `k` otherwise. -/
theorem restrictPerm_val (l : List (Fin n)) (hl : l.Nodup) (σ : Equiv.Perm (Fin n))
    (k : Fin l.length) :
    ((Lemma10.restrictPerm l hl σ k : Fin l.length) : ℕ) =
      if ∀ j (hj : j < l.length), σ l[j] ∈ l then l.idxOf (σ (l.get k)) else k := by
  by_cases h : ∀ x, σ x ∈ l ↔ x ∈ l
  · have h' := (restrict_forall_iff l σ).1 h
    rw [ite_eq_left h']
    have key := Lemma10.get_restrictPerm hl h k
    rw [← key, List.get_idxOf hl]
  · have h' : ¬ ∀ j (hj : j < l.length), σ l[j] ∈ l := fun h' =>
      h ((restrict_forall_iff l σ).2 h')
    rw [ite_eq_right h', Lemma10.restrictPerm, dite_eq_right h, Equiv.Perm.one_apply]

/-- A duplicate-free list of points of `Fin n` has at most `n` entries. -/
theorem length_le_of_nodup {l : List (Fin n)} (hl : l.Nodup) : l.length ≤ n := by
  have := hl.length_le_card
  rwa [Fintype.card_fin] at this

end RestrictF

/-! ### `RestrictPermW`: the restriction of a permutation to a list of points -/

namespace RestrictPermW

open Algorithm

/-- Input: the permutation `σ` (`PermAt`; preserved). -/
abbrev pa : Fin 15 := 0
/-- Input: the points `l` (a word array; preserved). -/
abbrev pl : Fin 15 := 1
/-- Input: the number of points (preserved). -/
abbrev nl : Fin 15 := 2
/-- The frontier. -/
abbrev frontier : Fin 15 := 3
/-- Output: the address of the restriction (`PermAt`). -/
abbrev res : Fin 15 := 4
/-- The degree of `σ`. -/
abbrev n : Fin 15 := 5
/-- The position table (the initial frontier). -/
abbrev pos : Fin 15 := 6
/-- Loop index. -/
abbrev k : Fin 15 := 7
/-- Scratch. -/
abbrev t : Fin 15 := 8
/-- `1` while every listed point is mapped into the list. -/
abbrev ok : Fin 15 := 9
/-- Constant one. -/
abbrev one : Fin 15 := 10
/-- Constant zero. -/
abbrev zero : Fin 15 := 11
/-- Address scratch. -/
abbrev a : Fin 15 := 12
/-- The first value cell of the result. -/
abbrev out1 : Fin 15 := 13
/-- The first value cell of `σ`. -/
abbrev pa1 : Fin 15 := 14

/-- `pos[k] ← n` (not listed). -/
def fillBody : Code .standard 15 := ram[ a ← pos + k; *a ← n; k ← k + one ]

/-- All points. -/
def fillLoop : Code .standard 15 := .loop (.lt k n) fillBody

/-- `pos[l[k]] ← k`. -/
def posBody : Code .standard 15 := ram[ a ← pl + k; t ← *a; a ← pos + t; *a ← k; k ← k + one ]

/-- All listed points. -/
def posLoop : Code .standard 15 := .loop (.lt k nl) posBody

/-- `ok ← 0` unless `σ (l[k])` is listed. -/
def chkBody : Code .standard 15 := ram[
  a ← pl + k; t ← *a; a ← pa1 + t; t ← *a; a ← pos + t; t ← *a;
  if t < n then [ t ← t ] else [ ok ← zero ]; k ← k + one ]

/-- All listed points. -/
def chkLoop : Code .standard 15 := .loop (.lt k nl) chkBody

/-- The value at position `k`: the position of `σ (l[k])` if `ok`, and `k` otherwise. -/
def outBody : Code .standard 15 := ram[
  if ok = one then [ a ← pl + k; t ← *a; a ← pa1 + t; t ← *a; a ← pos + t; t ← *a ]
  else [ t ← k ];
  a ← out1 + k; *a ← t; k ← k + one ]

/-- All positions. -/
def outLoop : Code .standard 15 := .loop (.lt k nl) outBody

/-- **The restriction of a permutation to a list of points** (refines `restrictPerm`
of `Algorithm/Lemma10F.lean`). -/
def program : Code .standard 15 := ram[
  one ← #1; zero ← #0; n ← *pa; pa1 ← pa + one; pos ← frontier;
  k ← #0; ⟪fillLoop⟫; k ← #0; ⟪posLoop⟫; ok ← #1; k ← #0; ⟪chkLoop⟫;
  res ← pos + n; *res ← nl; out1 ← res + one; k ← #0; ⟪outLoop⟫; frontier ← out1 + nl ]

/-- The instruction bound, for degree `N` and `m` points. -/
def time (N m : ℕ) : ℕ := 5 * N + 33 * m + 40

/-- The cells allocated: the position table and the result. -/
def alloc (N m : ℕ) : ℕ := N + 1 + m

set_option maxHeartbeats 8000000 in
/-- **The restriction of a permutation to a list of points.** With `σ` at `pa` (`PermAt`), a
duplicate-free list `l` of points at `P` (`WordsAt`, its length in `nl`), both below the frontier
`f`, and `f + alloc n |l|` fitting a word, `program` writes `restrictPerm l hl σ` (a permutation of
the positions `Fin |l|`) at `f + n` (`PermAt`; a position table for the points of `l` is kept at
`f`), within `time n |l|` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x : Data 15) {N f P : ℕ} {σ : Equiv.Perm (Fin N)} {l : List (Fin N)}
    (hl : l.Nodup) (hf : x.regs frontier = f) (hpa : PermAt w x.mem (x.regs pa) σ f)
    (hpl : x.regs pl = P) (hnl : x.regs nl = l.length) (hP : WordsAt x.mem P (l.map Fin.val) f)
    (hfit : Fits w (f + alloc N l.length)) :
    ∃ y, ExecWithin w program x y (time N l.length) ∧ y.regs res = f + N ∧
      PermAt w y.mem (f + N) (Lemma10.restrictPerm l hl σ) (y.regs frontier) ∧
      y.regs frontier = f + alloc N l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pl = P ∧ y.regs nl = l.length := by
  have hal : alloc N l.length = N + 1 + l.length := rfl
  have hlN := length_le_of_nodup hl
  have hPA := hpa.1
  have hPN : x.mem (x.regs pa) = N := hpa.2.1
  have hPv : ∀ i : Fin N, x.mem (x.regs pa + 1 + (i : ℕ)) = (σ i : ℕ) := hpa.2.2
  have hPf := hP.1
  rw [List.length_map] at hPf
  have hPl : ∀ j (hj : j < l.length), x.mem (P + j) = (l[j] : ℕ) := fun j hj => by
    rw [hP.2 j (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map]
  obtain ⟨PA, hPA'⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hPA'] at hPA hPN hPv
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  have f₀ : Fits w 0 := f₁.of_le (by omega)
  have fpa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  -- the setup
  unfold program
  wram_exec [hPA', hPN, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have b₀ : ∀ r : Fin 15, r ≠ one → r ≠ zero → r ≠ n → r ≠ pa1 → r ≠ pos → r ≠ k →
      y₀.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆; subst hy₀; wram_simp
  have hk₀ : y₀.regs k = 0 := by subst hy₀; wram_simp
  -- the position table: all points not listed
  obtain ⟨y₁, hy₁, ⟨c₁, c₂, c₃, c₄, cmem, cout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := n) (body := fillBody) (N := N) (T := 3)
      (fun c y => y.regs pos = f ∧ y.regs n = N ∧ y.regs one = 1 ∧
        (∀ r : Fin 15, r ≠ k → r ≠ a → y.regs r = y₀.regs r) ∧
        (∀ e, (e < f ∨ f + c ≤ e) → y.mem e = x.mem e) ∧ ∀ e < c, y.mem (f + e) = N)
      (fun y hy => hy.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, hmem, hout⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hmem hout hlt ⊢
        have fb : Fits w (f + c) := hfit.of_le (by omega)
        have fc : Fits w (c + 1) := hfit.of_le (by omega)
        unfold fillBody
        wram_exec [hc, h₁, h₂, h₃]
        refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃],
          fun r hr₁ hr₂ => ?_, fun e he => ?_, fun e he => ?_⟩, by wram_simp⟩
        · wram_simp
          exact h₄ r hr₁ hr₂
        · have : e ≠ f + c := by omega
          wram_simp
          exact hmem e (by omega)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
          · have : f + e ≠ f + c := by omega
            wram_simp
            exact hout e he
          · wram_simp)
      (by rw [hk₀]; exact Nat.zero_le _)
      (by
        rw [hk₀]
        subst hy₀
        exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r _ _ => rfl,
          fun e _ => rfl, fun e he => absurd he (Nat.not_lt_zero _)⟩)
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  have y₁pl : y₁.regs pl = P := by rw [c₄ pl (by decide) (by decide), b₀ pl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), hpl]
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hk₂ : y₂.regs k = 0 := by subst hy₂; wram_simp
  -- the positions of the listed points
  obtain ⟨y₃, hy₃, ⟨d₁, d₂, d₃, d₄, dmem, dpos⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := nl) (body := posBody)
      (N := l.length) (T := 5)
      (fun c y => y.regs pos = f ∧ y.regs pl = P ∧ y.regs one = 1 ∧
        (∀ r : Fin 15, r ≠ k → r ≠ a → r ≠ t → y.regs r = y₂.regs r) ∧
        (∀ e, (e < f ∨ f + N ≤ e) → y.mem e = x.mem e) ∧
        ∀ q : Fin N, y.mem (f + q) = if l.idxOf q < c then l.idxOf q else N)
      (fun y hy => by
        rw [hy.2.2.2.1 nl (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
        rw [c₄ nl (by decide) (by decide), b₀ nl (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), hnl])
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, hmem, hpos⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hpos hlt ⊢
        have hlc : y.mem (P + c) = (l[c] : ℕ) := by
          rw [hmem _ (Or.inl (by omega)), hPl c hlt]
        have hv := (l[c]).2
        have fa : Fits w (P + c) := hfit.of_le (by omega)
        have fb : Fits w (f + (l[c] : ℕ)) := hfit.of_le (by omega)
        have fc : Fits w (c + 1) := hfit.of_le (by omega)
        unfold posBody
        wram_exec [h₂, hc, hlc, h₁, h₃]
        refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃],
          fun r hr₁ hr₂ hr₃ => ?_, fun e he => ?_, fun q => ?_⟩, by wram_simp⟩
        · wram_simp
          exact h₄ r hr₁ hr₂ hr₃
        · have : e ≠ f + (l[c] : ℕ) := by omega
          wram_simp
          exact hmem e he
        · by_cases hq : q = l[c]
          · subst hq
            have hidx : l.idxOf l[c] = c := List.get_idxOf hl ⟨c, hlt⟩
            wram_simp
            rw [hidx, ite_eq_left (by omega)]
          · have hne : f + (q : ℕ) ≠ f + (l[c] : ℕ) := fun h => hq (Fin.ext (by omega))
            have hidx : l.idxOf q ≠ c := by
              intro h
              by_cases hm : q ∈ l
              · have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
                simp only [h] at this
                exact hq this.symm
              · have := List.idxOf_of_notMem hm
                omega
            wram_simp
            rw [hpos q]
            by_cases hlt' : l.idxOf q < c
            · rw [ite_eq_left hlt', ite_eq_left (by omega)]
            · rw [ite_eq_right hlt', ite_eq_right (by omega)])
      (by rw [hk₂]; exact Nat.zero_le _)
      (by
        rw [hk₂]
        have hm₂ : ∀ e, (e < f ∨ f + N ≤ e) → y₂.mem e = x.mem e := fun e he => by
          rw [em₂]; exact cmem e (by omega)
        refine ⟨by subst hy₂; wram_simp [c₁], by subst hy₂; wram_simp [y₁pl],
          by subst hy₂; wram_simp [c₃], fun r _ _ _ => rfl, hm₂, fun q => ?_⟩
        rw [ite_eq_right (by omega), em₂, cout q q.2])
  rw [hk₂, Nat.sub_zero] at hy₃
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
  have hk₄ : y₄.regs k = 0 := by subst hy₄; wram_simp
  have hpos₃ : ∀ q : Fin N, y₃.mem (f + q) = if q ∈ l then l.idxOf q else N := by
    intro q
    rw [dpos q]
    by_cases hm : q ∈ l
    · rw [ite_eq_left (List.idxOf_lt_length_of_mem hm), ite_eq_left hm]
    · rw [ite_eq_right (by rw [List.idxOf_of_notMem hm]; omega), ite_eq_right hm]
  have y₃pa1 : y₃.regs pa1 = PA + 1 := by
    rw [d₄ pa1 (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
    rw [c₄ pa1 (by decide) (by decide)]; subst hy₀; wram_simp
  have y₃n : y₃.regs n = N := by
    rw [d₄ n (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [c₂]
  have y₃nl : y₃.regs nl = l.length := by
    rw [d₄ nl (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
    rw [c₄ nl (by decide) (by decide), b₀ nl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hnl]
  have y₃zero : y₃.regs zero = 0 := by
    rw [d₄ zero (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
    rw [c₄ zero (by decide) (by decide)]; subst hy₀; wram_simp
  -- the test that every listed point is mapped into the list
  obtain ⟨y₅, hy₅, ⟨e₁, e₂, e₃, e₄, e₅, emem, eok⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := nl) (body := chkBody)
      (N := l.length) (T := 10)
      (fun c y => y.regs pos = f ∧ y.regs pl = P ∧ y.regs one = 1 ∧ y.regs pa1 = PA + 1 ∧
        (∀ r : Fin 15, r ≠ k → r ≠ a → r ≠ t → r ≠ ok → y.regs r = y₄.regs r) ∧
        y.mem = y₃.mem ∧
        ((y.regs ok = 1 ∧ ∀ j (hj : j < l.length), j < c → σ l[j] ∈ l) ∨
          (y.regs ok = 0 ∧ ∃ j, ∃ hj : j < l.length, j < c ∧ σ l[j] ∉ l)))
      (fun y hy => by
        rw [hy.2.2.2.2.1 nl (by decide) (by decide) (by decide) (by decide)]; subst hy₄; wram_simp
        exact y₃nl)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, hmem, hok⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hok hlt ⊢
        have hyn : y.regs n = N := by
          rw [h₅ n (by decide) (by decide) (by decide) (by decide)]; subst hy₄; wram_simp [y₃n]
        have hyzero : y.regs zero = 0 := by
          rw [h₅ zero (by decide) (by decide) (by decide) (by decide)]; subst hy₄
          wram_simp [y₃zero]
        have hlc : y.mem (P + c) = (l[c] : ℕ) := by
          rw [hmem, dmem _ (Or.inl (by omega)), hPl c hlt]
        have hv := (l[c]).2
        have hσc : y.mem (PA + 1 + (l[c] : ℕ)) = (σ l[c] : ℕ) := by
          rw [hmem, dmem _ (Or.inl (by omega)), hPv]
        have hσv := (σ l[c]).2
        have hposσ : y.mem (f + (σ l[c] : ℕ)) = if σ l[c] ∈ l then l.idxOf (σ l[c]) else N := by
          rw [hmem, hpos₃]
        have fa : Fits w (P + c) := hfit.of_le (by omega)
        have fb : Fits w (PA + 1 + (l[c] : ℕ)) := hfit.of_le (by omega)
        have fd : Fits w (f + (σ l[c] : ℕ)) := hfit.of_le (by omega)
        have fc : Fits w (c + 1) := hfit.of_le (by omega)
        by_cases hm : σ l[c] ∈ l
        · have hil := List.idxOf_lt_length_of_mem hm
          rw [ite_eq_left hm] at hposσ
          have fi : Fits w (l.idxOf (σ l[c])) := hfit.of_le (by omega)
          unfold chkBody
          wram_exec [h₂, hc, hlc, h₄, hσc, h₁, hposσ, hyn, h₃]
          refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
            fun r hr₁ hr₂ hr₃ hr₄ => ?_, by wram_simp [hmem], ?_⟩, by wram_simp⟩
          · wram_simp
            exact h₅ r hr₁ hr₂ hr₃ hr₄
          · rcases hok with ⟨hok1, hall⟩ | ⟨hok0, j, hj, hjc, hjn⟩
            · left
              refine ⟨by wram_simp [hok1], fun j hj hjc => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hjc with hjc | rfl
              · exact hall j hj hjc
              · exact hm
            · right
              exact ⟨by wram_simp [hok0], j, hj, by omega, hjn⟩
        · rw [ite_eq_right hm] at hposσ
          have fN : Fits w N := hfit.of_le (by omega)
          unfold chkBody
          wram_exec [h₂, hc, hlc, h₄, hσc, h₁, hposσ, hyn, h₃, hyzero]
          refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃],
            by wram_simp [h₄], fun r hr₁ hr₂ hr₃ hr₄ => ?_, by wram_simp [hmem], ?_⟩, by wram_simp⟩
          · wram_simp
            exact h₅ r hr₁ hr₂ hr₃ hr₄
          · right
            exact ⟨by wram_simp, c, hlt, by omega, hm⟩)
      (by rw [hk₄]; exact Nat.zero_le _)
      (by
        rw [hk₄]
        refine ⟨by subst hy₄; wram_simp [d₁], by subst hy₄; wram_simp [d₂],
          by subst hy₄; wram_simp [d₃], by subst hy₄; wram_simp [y₃pa1],
          fun r _ _ _ _ => rfl, em₄, Or.inl ⟨by subst hy₄; wram_simp, fun j _ hj => absurd hj
            (Nat.not_lt_zero _)⟩⟩)
  rw [hk₄, Nat.sub_zero] at hy₅
  refine WP.of_execWithin hy₅ ?_
  have y₅n : y₅.regs n = N := by
    rw [e₅ n (by decide) (by decide) (by decide) (by decide)]; subst hy₄; wram_simp [y₃n]
  have y₅nl : y₅.regs nl = l.length := by
    rw [e₅ nl (by decide) (by decide) (by decide) (by decide)]; subst hy₄; wram_simp [y₃nl]
  have fR : Fits w (f + N) := hfit.of_le (by omega)
  have fR1 : Fits w (f + N + 1) := hfit.of_le (by omega)
  -- the test as one proposition
  obtain ⟨OK, hOK, hOKv⟩ : ∃ OK, y₅.regs ok = OK ∧
      ((OK = 1 ∧ ∀ j (hj : j < l.length), σ l[j] ∈ l) ∨
        (OK = 0 ∧ ¬ ∀ j (hj : j < l.length), σ l[j] ∈ l)) := by
    rcases eok with ⟨h1, hall⟩ | ⟨h0, j, hj, -, hjn⟩
    · exact ⟨1, h1, Or.inl ⟨rfl, fun j hj => hall j hj hj⟩⟩
    · exact ⟨0, h0, Or.inr ⟨rfl, fun hall => hjn (hall j hj)⟩⟩
  wram_exec [e₁, y₅n, y₅nl, e₃]
  refine WP.name fun y₆ hy₆ => ?_
  have em₆ : y₆.mem = Function.update y₅.mem (f + N) l.length := by subst hy₆; rfl
  have hk₆ : y₆.regs k = 0 := by subst hy₆; wram_simp
  -- the values of the restriction
  obtain ⟨y₇, hy₇, ⟨o₁, o₂, o₃, o₄, o₅, omem, oval⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := nl) (body := outBody)
      (N := l.length) (T := 12)
      (fun c y => y.regs pos = f ∧ y.regs pl = P ∧ y.regs one = 1 ∧ y.regs pa1 = PA + 1 ∧
        (∀ r : Fin 15, r ≠ k → r ≠ a → r ≠ t → y.regs r = y₆.regs r) ∧
        (∀ e, (e < f + N + 1 ∨ f + N + 1 + c ≤ e) → y.mem e = y₆.mem e) ∧
        ∀ j (hj : j < l.length), j < c →
          y.mem (f + N + 1 + j) = (Lemma10.restrictPerm l hl σ ⟨j, hj⟩ : ℕ))
      (fun y hy => by
        rw [hy.2.2.2.2.1 nl (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅nl])
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, hmem, hval⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hmem hval hlt ⊢
        have hyok : y.regs ok = OK := by
          rw [h₅ ok (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [hOK]
        have hyone : y.regs one = 1 := h₃
        have hyout1 : y.regs out1 = f + N + 1 := by
          rw [h₅ out1 (by decide) (by decide) (by decide)]; subst hy₆; wram_simp
        have hlc : y.mem (P + c) = (l[c] : ℕ) := by
          rw [hmem _ (Or.inl (by omega)), em₆, Function.update_of_ne (by omega), emem,
            dmem _ (Or.inl (by omega)), hPl c hlt]
        have hv := (l[c]).2
        have hσc : y.mem (PA + 1 + (l[c] : ℕ)) = (σ l[c] : ℕ) := by
          rw [hmem _ (Or.inl (by omega)), em₆, Function.update_of_ne (by omega), emem,
            dmem _ (Or.inl (by omega)), hPv]
        have hσv := (σ l[c]).2
        have hrv := restrictPerm_val l hl σ ⟨c, hlt⟩
        have fa : Fits w (P + c) := hfit.of_le (by omega)
        have fb : Fits w (PA + 1 + (l[c] : ℕ)) := hfit.of_le (by omega)
        have fd : Fits w (f + (σ l[c] : ℕ)) := hfit.of_le (by omega)
        have fo : Fits w (f + N + 1 + c) := hfit.of_le (by omega)
        have fc : Fits w (c + 1) := hfit.of_le (by omega)
        have fcl : Fits w c := hfit.of_le (by omega)
        rcases hOKv with ⟨rfl, hall⟩ | ⟨rfl, hnot⟩
        · have hm := hall c hlt
          have hil := List.idxOf_lt_length_of_mem hm
          have hposσ : y.mem (f + (σ l[c] : ℕ)) = l.idxOf (σ l[c]) := by
            rw [hmem _ (Or.inl (by omega)), em₆, Function.update_of_ne (by omega), emem,
              hpos₃, ite_eq_left hm]
          have fi : Fits w (l.idxOf (σ l[c])) := hfit.of_le (by omega)
          rw [ite_eq_left hall] at hrv
          unfold outBody
          wram_exec [hyok, hyone, h₂, hc, hlc, h₄, hσc, h₁, hposσ, hyout1]
          refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
            fun r hr₁ hr₂ hr₃ => ?_, fun e he => ?_, fun j hj hjc => ?_⟩, by wram_simp⟩
          · wram_simp
            exact h₅ r hr₁ hr₂ hr₃
          · have : e ≠ f + N + 1 + c := by omega
            wram_simp
            exact hmem e (by omega)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hjc with hjc | rfl
            · have : f + N + 1 + j ≠ f + N + 1 + c := by omega
              wram_simp
              exact hval j hj hjc
            · wram_simp
              rw [hrv]
              rfl
        · rw [ite_eq_right hnot] at hrv
          unfold outBody
          wram_exec [hyok, hyone, hc, hyout1]
          refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
            fun r hr₁ hr₂ hr₃ => ?_, fun e he => ?_, fun j hj hjc => ?_⟩, by wram_simp⟩
          · wram_simp
            exact h₅ r hr₁ hr₂ hr₃
          · have : e ≠ f + N + 1 + c := by omega
            wram_simp
            exact hmem e (by omega)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hjc with hjc | rfl
            · have : f + N + 1 + j ≠ f + N + 1 + c := by omega
              wram_simp
              exact hval j hj hjc
            · wram_simp
              rw [hrv])
      (by rw [hk₆]; exact Nat.zero_le _)
      (by
        rw [hk₆]
        refine ⟨by subst hy₆; wram_simp [e₁], by subst hy₆; wram_simp [e₂],
          by subst hy₆; wram_simp [e₃], by subst hy₆; wram_simp [e₄], fun r _ _ _ => rfl,
          fun e _ => rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩)
  rw [hk₆, Nat.sub_zero] at hy₇
  refine WP.of_execWithin hy₇ ?_
  have y₇out1 : y₇.regs out1 = f + N + 1 := by
    rw [o₅ out1 (by decide) (by decide) (by decide)]; subst hy₆; wram_simp
  have y₇nl : y₇.regs nl = l.length := by
    rw [o₅ nl (by decide) (by decide) (by decide)]; subst hy₆; wram_simp [y₅nl]
  have fF : Fits w (f + N + 1 + l.length) := hfit.of_le (by omega)
  wram_exec [y₇out1, y₇nl]
  have hmid : ∀ c, c < f → y₇.mem c = x.mem c := fun c hc => by
    rw [omem c (Or.inl (by omega)), em₆, Function.update_of_ne (by omega), emem,
      dmem c (Or.inl hc)]
  refine ⟨by unfold time; omega, ?_, ⟨by wram_simp; omega, ?_, fun i => ?_⟩, by wram_simp; omega,
    fun c hc => by wram_simp; exact hmid c hc, ?_, ?_, ?_⟩
  · wram_simp
    rw [o₅ res (by decide) (by decide) (by decide)]; subst hy₆; wram_simp
  · wram_simp
    rw [omem (f + N) (Or.inl (by omega)), em₆, Function.update_self]
  · wram_simp
    exact oval i i.2 i.2
  · wram_simp
    rw [o₅ pa (by decide) (by decide) (by decide)]; subst hy₆; wram_simp
    rw [e₅ pa (by decide) (by decide) (by decide) (by decide)]; subst hy₄; wram_simp
    rw [d₄ pa (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
    rw [c₄ pa (by decide) (by decide), b₀ pa (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  · wram_simp [o₂]
  · wram_simp [y₇nl]

/-- `RestrictPermW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (gr : Fin 15 → Fin r) (hgr : gr.Injective) (x : Data r)
    {N f P : ℕ} {σ : Equiv.Perm (Fin N)} {l : List (Fin N)} (hl : l.Nodup)
    (hf : x.regs (gr frontier) = f) (hpa : PermAt w x.mem (x.regs (gr pa)) σ f)
    (hpl : x.regs (gr pl) = P) (hnl : x.regs (gr nl) = l.length)
    (hP : WordsAt x.mem P (l.map Fin.val) f) (hfit : Fits w (f + alloc N l.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time N l.length) ∧ y.regs (gr res) = f + N ∧
      PermAt w y.mem (f + N) (Lemma10.restrictPerm l hl σ) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + alloc N l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr pl) = P ∧ y.regs (gr nl) = l.length ∧
      ∀ q, (∀ q', gr q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hl hf hpa hpl hnl hP hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RestrictPermW

/-! ### `RhoW`: the action `ρ` of Lemma 10 on the word RAM -/

/-- Raising the bound keeps a list of lists of permutations valid. -/
theorem permListListAt_raise {w : ℕ} {m : ℕ → ℕ} {q N f f' : ℕ}
    {L : List (List (Equiv.Perm (Fin N)))} (h : PermListListAt w m q L f) (hf : f ≤ f') :
    PermListListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

namespace RhoW

open Algorithm Algorithm.AltFactors AltFactorsW

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The bank of the routines: register `j` of a routine with `k ≤ 32 + (96 + bk CM CQ)`
registers is register `32 + j`. -/
def rbk (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {k : ℕ}
    (hk : k ≤ 32 + (96 + AltFactorsW.bk CM CQ)) (j : Fin k) :
    Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem rbk_injective (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {k : ℕ}
    (hk : k ≤ 32 + (96 + AltFactorsW.bk CM CQ)) : (rbk CM CQ hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [rbk] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem rbk_ne (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {k : ℕ}
    (hk : k ≤ 32 + (96 + AltFactorsW.bk CM CQ)) (j : Fin k)
    (i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) (hi : i.val < 32) : rbk CM CQ hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [rbk] at this
  omega

/-- `SumPermW` fits the bank. -/
theorem k14 (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    14 ≤ 32 + (96 + AltFactorsW.bk CM CQ) := by omega
/-- `RestrictPermW` fits the bank. -/
theorem k15 (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    15 ≤ 32 + (96 + AltFactorsW.bk CM CQ) := by omega
/-- `PermOf3W` fits the bank. -/
theorem k32 (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    32 ≤ 32 + (96 + AltFactorsW.bk CM CQ) := by omega
/-- `AltFactorsW.factorPerm` fits the bank. -/
theorem kF (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    96 + AltFactorsW.bk CM CQ ≤ 32 + (96 + AltFactorsW.bk CM CQ) := by omega
/-- `AltFactors3W.acCode` fits the bank. -/
theorem kA (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    32 + (96 + AltFactorsW.bk CM CQ) ≤ 32 + (96 + AltFactorsW.bk CM CQ) := le_rfl

section Regs

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- Input: the integer table of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨0, by omega⟩
/-- Input: the factor generators `Ts` (`PermListListAt`; preserved). -/
abbrev pT : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨1, by omega⟩
/-- Input: the radical generators `gR` (`PermListAt`; preserved). -/
abbrev pR : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨2, by omega⟩
/-- Input: the indices `I_B` (a word array; preserved). -/
abbrev pB : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨3, by omega⟩
/-- Input: `|I_B|` (preserved). -/
abbrev nB : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨7, by omega⟩
/-- Output: the address of `ρ g` (`PermAt`). -/
abbrev res : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨8, by omega⟩
/-- The address of `permOf3 g`. -/
abbrev pH : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨9, by omega⟩
/-- The degree `3^d`. -/
abbrev nN : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨10, by omega⟩
/-- The address of the action on `Ω_A`. -/
abbrev pA : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨11, by omega⟩
/-- The address of the factor permutation. -/
abbrev pF : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨12, by omega⟩
/-- The address of its restriction to `I_B`. -/
abbrev pI : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨13, by omega⟩
/-- Bank register `PermOf3W.pt`. -/
abbrev oPt : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨32, by omega⟩
/-- Bank register `PermOf3W.beta`. -/
abbrev oBeta : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨33, by omega⟩
/-- Bank register `PermOf3W.frontier`. -/
abbrev oFr : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨34, by omega⟩
/-- Bank register `PermOf3W.res`. -/
abbrev oRes : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨35, by omega⟩
/-- Bank register `AltFactors3W.uT`. -/
abbrev uT' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨64, by omega⟩
/-- Bank register `AltFactors3W.uR`. -/
abbrev uR' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨65, by omega⟩
/-- Bank register `AltFactors3W.uH`. -/
abbrev uH' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨66, by omega⟩
/-- Bank register `AltFactors3W.uN`. -/
abbrev uN' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨67, by omega⟩
/-- Bank register `AltFactors3W.uBeta`. -/
abbrev uBeta' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨68, by omega⟩
/-- Bank register `AltFactors3W.uHalf`. -/
abbrev uHalf' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨69, by omega⟩
/-- Bank register `AltFactors3W.uFr`. -/
abbrev uFr' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨83, by omega⟩
/-- Bank register `AltFactors3W.zRes`. -/
abbrev zRes' : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨53, by omega⟩
/-- Bank register `AltFactorsW.pT`. -/
abbrev fT : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨32, by omega⟩
/-- Bank register `AltFactorsW.pR`. -/
abbrev fR : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨33, by omega⟩
/-- Bank register `AltFactorsW.ph`. -/
abbrev fH : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨34, by omega⟩
/-- Bank register `AltFactorsW.beta`. -/
abbrev fBeta : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨36, by omega⟩
/-- Bank register `AltFactorsW.half`. -/
abbrev fHalf : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨37, by omega⟩
/-- Bank register `AltFactorsW.frontier`. -/
abbrev fFr : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨51, by omega⟩
/-- Bank register `AltFactorsW.res`. -/
abbrev fRes : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨52, by omega⟩
/-- Bank register `RestrictPermW.pa`. -/
abbrev rPa : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨32, by omega⟩
/-- Bank register `RestrictPermW.pl`. -/
abbrev rPl : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨33, by omega⟩
/-- Bank register `RestrictPermW.nl`. -/
abbrev rNl : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨34, by omega⟩
/-- Bank register `RestrictPermW.frontier`. -/
abbrev rFr : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨35, by omega⟩
/-- Bank register `RestrictPermW.res`. -/
abbrev rRes : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨36, by omega⟩
/-- Bank register `SumPermW.pa`. -/
abbrev sPa : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨32, by omega⟩
/-- Bank register `SumPermW.pb`. -/
abbrev sPb : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨33, by omega⟩
/-- Bank register `SumPermW.frontier`. -/
abbrev sFr : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨34, by omega⟩
/-- Bank register `SumPermW.res`. -/
abbrev sRes : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ⟨35, by omega⟩

end Regs

/-- Stage A: `h = permOf3 g` (`PermOf3W`), its degree, and the action on `Ω_A`
(`AltFactors3W.acCode`). -/
def stageA (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ram[
  oPt ← pg; oBeta ← beta; oFr ← frontier;
  ⟪PermOf3W.program.rename (rbk CM CQ (k32 CM CQ))⟫; pH ← oRes; frontier ← oFr; nN ← *pH;
  uT' ← pT; uR' ← pR; uH' ← pH; uN' ← nN; uBeta' ← beta; uHalf' ← half; uFr' ← frontier;
  ⟪(AltFactors3W.acCode CM CQ).rename (rbk CM CQ (kA CM CQ))⟫; pA ← zRes'; frontier ← uFr' ]

/-- Stage B: the factor permutation (`AltFactorsW.factorPerm`), its restriction to `I_B`
(`RestrictPermW`), and the sum with the action on `Ω_A` (`SumPermW`). -/
def stageB (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ram[
  fT ← pT; fR ← pR; fH ← pH; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪(AltFactorsW.factorPerm CM CQ).rename (rbk CM CQ (kF CM CQ))⟫; pF ← fRes; frontier ← fFr;
  rPa ← pF; rPl ← pB; rNl ← nB; rFr ← frontier;
  ⟪RestrictPermW.program.rename (rbk CM CQ (k15 CM CQ))⟫; pI ← rRes; frontier ← rFr;
  sPa ← pA; sPb ← pI; sFr ← frontier;
  ⟪SumPermW.program.rename (rbk CM CQ (k14 CM CQ))⟫; res ← sRes; frontier ← sFr ]

/-- **The action `ρ` of Lemma 10** (refines `Lemma10.omegaPerm M OL Ts gR (permOf3 g)`, hence
`Lemma10.rhoCore` and `Lemma10.rhoF`, exactly). -/
def program (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (32 + (96 + AltFactorsW.bk CM CQ))) := ram[
  ⟪stageA CM CQ⟫; ⟪stageB CM CQ⟫ ]

/-- The [LST26] bound on the size of one block of `Ω_A` (`altDeg_le`), for degree `N` and
generator lists of at most `L` entries. -/
abbrev qBound (CQ : SimpleQuotientRepCode OQ) (N L : ℕ) : ℕ := citedPolyBound CQ.c (N + 2 * L)

/-- The cells allocated by stage A. -/
def allocA (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L : ℕ) : ℕ :=
  PermOf3W.alloc d + AltFactors3W.acAlloc CM CQ (3 ^ d) k L

/-- The cells allocated by stage B. -/
def allocB (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L : ℕ) : ℕ :=
  factorPermAlloc CM (3 ^ d) k L + RestrictPermW.alloc k k +
    SumPermW.alloc (k * qBound CQ (3 ^ d) L) k

/-- **The cells allocated**, for dimension `d`, `k` factors whose lists `Tsᵢ ++ gR` have at most
`L` entries. -/
def alloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L : ℕ) : ℕ :=
  allocA CM CQ d k L + allocB CM CQ d k L

/-- The instruction bound of stage A, with `Lg` a digit bound on the entries of `g`. -/
def timeA (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L : ℕ) : ℕ :=
  PermOf3W.time d Lg + AltFactors3W.acTime CM CQ (3 ^ d) k L + 30

/-- The instruction bound of stage B. -/
def timeB (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L : ℕ) : ℕ :=
  factorPermTime CM (3 ^ d) k L + RestrictPermW.time k k +
    SumPermW.time (k * qBound CQ (3 ^ d) L) k + 30

/-- **The instruction bound**, for dimension `d`, `k` factors whose lists `Tsᵢ ++ gR` have at
most `L` entries, and a digit bound `Lg` on the entries of `g`. -/
def time (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L : ℕ) : ℕ :=
  timeA CM CQ d k Lg L + timeB CM CQ d k L

/-- `|Ω_A|` is at most `|Ts|` times the [LST26] bound. -/
theorem altTotal_le (CQ : SimpleQuotientRepCode OQ) {N L : ℕ}
    {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L) :
    altTotal OM OQ Ts gR ≤ Ts.length * qBound CQ N L := by
  rw [altF_altTotal_eq]
  exact altSum_le (OM := OM) CQ hL Ts.length le_rfl

/-- `I_B` has at most `|Ts|` entries. -/
theorem length_ibIdx_le {N : ℕ} (Ts : List (List (Equiv.Perm (Fin N))))
    (gR : List (Equiv.Perm (Fin N))) : (Lemma10.ibIdx OM OQ Ts gR).length ≤ Ts.length := by
  unfold Lemma10.ibIdx
  exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])

/-- **The state after stage A** from `x` (initial frontier `f`). -/
structure APost (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ)
    (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d : ℕ}
    (Ts : List (List (Equiv.Perm (Fin (3 ^ d))))) (gR : List (Equiv.Perm (Fin (3 ^ d))))
    (h : Equiv.Perm (Fin (3 ^ d))) (f L : ℕ)
    (y : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) : Prop where
  keep : ∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 32 → i ≠ pH → i ≠ nN →
    i ≠ pA → i ≠ frontier → y.regs i = x.regs i
  hperm : PermAt w y.mem (y.regs pH) h (y.regs frontier)
  act : PermAt w y.mem (y.regs pA) (altActionF OM OQ Ts gR h) (y.regs frontier)
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + allocA CM CQ d Ts.length L
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage A.** -/
theorem stageA_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d f Lg L : ℕ}
    {g : GL (Fin d) ℤ} {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))}
    {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + allocA CM CQ d Ts.length L)) :
    ∃ y, ExecWithin w (stageA CM CQ) x y (timeA CM CQ d Ts.length Lg L) ∧
      APost CM CQ w x Ts gR (permOf3 g) f L y := by
  have hal : allocA CM CQ d Ts.length L =
      PermOf3W.alloc d + AltFactors3W.acAlloc CM CQ (3 ^ d) Ts.length L := rfl
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hg
  unfold stageA
  wram_exec [hf, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ oPt := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ oBeta := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ oFr := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    subst hx₁
    wram_simp
  -- `h = permOf3 g`
  wram_call (PermOf3W.exec (x₁.comap (rbk CM CQ (k32 CM CQ))) (w := w) (dim := d) (T := T)
      (g := g) (f := f) (L := Lg)
      (by show x₁.regs oBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs oFr = f; subst hx₁; wram_simp)
      (by show IntTableAt w x₁.mem (x₁.regs oPt) T f
          rw [em₁, show x₁.regs oPt = x.regs pg by subst hx₁; wram_simp]; exact hT)
      hrows hcols hent
      (fun i hi j hj => by
        have := hent ⟨i, hi⟩ ⟨j, hj⟩
        simp only at this
        rw [this]; exact hLg _ _)
      (hfit.of_le (by omega)))
    renamed (rbk_injective CM CQ (k32 CM CQ)) with y₁ ⟨⟨hres₁, hP₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs oRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs oFr = v := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem f (permOf3 g) F₁ := by rw [← hF₁]; exact hP₁
  have hhi₁' : F₁ ≤ f + PermOf3W.alloc d := by rw [← hF₁]; exact hhi₁
  have hlo₁ := hP₁'.1
  have hdeg₁ : y₁.mem f = 3 ^ d := hP₁'.2.1
  have k₁ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      y₁.regs r = x₁.regs r := fun r hr => hout₁ r fun q => rbk_ne CM CQ (k32 CM CQ) q r hr
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pT : y₁.regs pT = x.regs pT := by rw [k₁ pT (by simp), g₁ pT (by simp)]
  have y₁pR : y₁.regs pR = x.regs pR := by rw [k₁ pR (by simp), g₁ pR (by simp)]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), g₁ half (by simp), hhalf]
  wram_exec [hres₁', hF₁, hdeg₁, y₁pT, y₁pR, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 → r ≠ pH →
      r ≠ frontier → r ≠ nN → x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ uT' := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ uR' := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ uH' := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ uN' := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ uBeta' := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₆ : r ≠ uHalf' := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    have n₇ : r ≠ uFr' := Fin.ne_of_val_ne (by show r.val ≠ 83; omega)
    subst hx₂
    wram_simp
  -- the action on `Ω_A`
  wram_call (AltFactors3W.ac_exec (OM := OM) (OQ := OQ) CM CQ hw
      (x₂.comap (rbk CM CQ (kA CM CQ))) (N := 3 ^ d) (f := F₁) (L := L) (Ts := Ts) (gR := gR)
      (h := permOf3 g)
      (by show x₂.regs uFr' = F₁; subst hx₂; wram_simp)
      (by show x₂.regs uN' = 3 ^ d; subst hx₂; wram_simp)
      (by show x₂.regs uBeta' = radix w; subst hx₂; wram_simp)
      (by show x₂.regs uHalf' = w / 2; subst hx₂; wram_simp)
      (by show PermListListAt w x₂.mem (x₂.regs uT') Ts F₁
          rw [em₂, show x₂.regs uT' = x.regs pT by subst hx₂; wram_simp]
          exact permListListAt_raise (hTs.mono_mem m₁) (by omega))
      (by show PermListAt w x₂.mem (x₂.regs uR') gR F₁
          rw [em₂, show x₂.regs uR' = x.regs pR by subst hx₂; wram_simp]
          exact (hR.mono_mem m₁).mono (by omega))
      (by show PermAt w x₂.mem (x₂.regs uH') (permOf3 g) F₁
          rw [em₂, show x₂.regs uH' = f by subst hx₂; wram_simp]; exact hP₁')
      hL (hfit.of_le (by omega)))
    renamed (rbk_injective CM CQ (kA CM CQ)) with y₂ ⟨⟨hA₂, hAlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨A₂, hA₂'⟩ : ∃ v, y₂.regs zRes' = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs uFr' = v := ⟨_, rfl⟩
  have hAct : PermAt w y₂.mem A₂ (altActionF OM OQ Ts gR (permOf3 g)) F₂ := by
    rw [← hA₂', ← hF₂]; exact hA₂
  have hAlo : F₁ ≤ A₂ := by rw [← hA₂']; exact hAlo₂
  have hhi₂' : F₂ ≤ F₁ + AltFactors3W.acAlloc CM CQ (3 ^ d) Ts.length L := by
    rw [← hF₂]; exact hhi₂
  have hAF := hAct.1
  have k₂ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      y₂.regs r = x₂.regs r := fun r hr => hout₂ r fun q => rbk_ne CM CQ (kA CM CQ) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  wram_exec [hA₂', hF₂]
  refine ⟨by unfold timeA; omega, ⟨fun i hi h₁ h₂ h₃ h₄ => ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₄ h₂, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ pH (by simp)]
    subst hx₂; wram_simp
    exact (hP₁'.mono_mem m₂).mono (by omega)
  · wram_simp
    exact hAct
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-- **The state after stage B** from `x` (frontier `F` before it). -/
structure BPost (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ)
    (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d : ℕ}
    (Ts : List (List (Equiv.Perm (Fin (3 ^ d))))) (gR : List (Equiv.Perm (Fin (3 ^ d))))
    (h : Equiv.Perm (Fin (3 ^ d))) (F L : ℕ)
    (y : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) : Prop where
  keep : ∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 32 → i ≠ pF → i ≠ pI →
    i ≠ res → i ≠ frontier → y.regs i = x.regs i
  out : PermAt w y.mem (y.regs res) (Lemma10.omegaPerm OM OQ Ts gR h) (y.regs frontier)
  res_ge : F ≤ y.regs res
  hi : y.regs frontier ≤ F + allocB CM CQ d Ts.length L
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage B.** -/
theorem stageB_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d F L PB : ℕ}
    {h : Equiv.Perm (Fin (3 ^ d))} {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))}
    {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hf : x.regs frontier = F) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hTs : PermListListAt w x.mem (x.regs pT) Ts F) (hR : PermListAt w x.mem (x.regs pR) gR F)
    (hh : PermAt w x.mem (x.regs pH) h F)
    (hA : PermAt w x.mem (x.regs pA) (altActionF OM OQ Ts gR h) F)
    (hpB : x.regs pB = PB) (hnB : x.regs nB = (Lemma10.ibIdx OM OQ Ts gR).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) F)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (F + allocB CM CQ d Ts.length L)) :
    ∃ y, ExecWithin w (stageB CM CQ) x y (timeB CM CQ d Ts.length L) ∧
      BPost CM CQ w x Ts gR h F L y := by
  have hal : allocB CM CQ d Ts.length L = factorPermAlloc CM (3 ^ d) Ts.length L +
      RestrictPermW.alloc Ts.length Ts.length +
      SumPermW.alloc (Ts.length * qBound CQ (3 ^ d) L) Ts.length := rfl
  have hBl := length_ibIdx_le (OM := OM) (OQ := OQ) Ts gR
  have hAl := altTotal_le (OM := OM) CQ hL
  have hRA : RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length ≤
      RestrictPermW.alloc Ts.length Ts.length := by unfold RestrictPermW.alloc; omega
  have hSA : SumPermW.alloc (altTotal OM OQ Ts gR) (Lemma10.ibIdx OM OQ Ts gR).length ≤
      SumPermW.alloc (Ts.length * qBound CQ (3 ^ d) L) Ts.length := by
    unfold SumPermW.alloc; omega
  have hRT : RestrictPermW.time Ts.length (Lemma10.ibIdx OM OQ Ts gR).length ≤
      RestrictPermW.time Ts.length Ts.length := by unfold RestrictPermW.time; omega
  have hST : SumPermW.time (altTotal OM OQ Ts gR) (Lemma10.ibIdx OM OQ Ts gR).length ≤
      SumPermW.time (Ts.length * qBound CQ (3 ^ d) L) Ts.length := by
    unfold SumPermW.time; omega
  unfold stageB
  wram_exec [hf, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ fT := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ fR := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ fH := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ fBeta := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₅ : r ≠ fHalf := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    have n₆ : r ≠ fFr := Fin.ne_of_val_ne (by show r.val ≠ 51; omega)
    subst hx₁
    wram_simp
  -- the factor permutation
  wram_call (factorPerm_exec (OM := OM) (OQ := OQ) CM CQ hw (x₁.comap (rbk CM CQ (kF CM CQ)))
      (N := 3 ^ d) (f := F) (L := L) (Ts := Ts) (gR := gR) (h := h)
      (by show x₁.regs fFr = F; subst hx₁; wram_simp)
      (by show x₁.regs fBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs fHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListListAt w x₁.mem (x₁.regs fT) Ts F
          rw [em₁, show x₁.regs fT = x.regs pT by subst hx₁; wram_simp]; exact hTs)
      (by show PermListAt w x₁.mem (x₁.regs fR) gR F
          rw [em₁, show x₁.regs fR = x.regs pR by subst hx₁; wram_simp]; exact hR)
      (by show PermAt w x₁.mem (x₁.regs fH) h F
          rw [em₁, show x₁.regs fH = x.regs pH by subst hx₁; wram_simp]; exact hh)
      hL (hfit.of_le (by omega)))
    renamed (rbk_injective CM CQ (kF CM CQ)) with y₁
      ⟨⟨-, hP₁, hPlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨P₁, hP₁'⟩ : ∃ v, y₁.regs fRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs fFr = v := ⟨_, rfl⟩
  have hFP : PermAt w y₁.mem P₁ (factorPermF OM Ts gR h) F₁ := by
    rw [← hP₁', ← hF₁]; exact hP₁
  have hPlo : F + Ts.length ≤ P₁ := by rw [← hP₁']; exact hPlo₁
  have hhi₁' : F₁ ≤ F + factorPermAlloc CM (3 ^ d) Ts.length L := by rw [← hF₁]; exact hhi₁
  have hFPF := hFP.1
  have k₁ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      y₁.regs r = x₁.regs r := fun r hr => hout₁ r fun q => rbk_ne CM CQ (kF CM CQ) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pB : y₁.regs pB = PB := by rw [k₁ pB (by simp), g₁ pB (by simp), hpB]
  have y₁nB : y₁.regs nB = (Lemma10.ibIdx OM OQ Ts gR).length := by
    rw [k₁ nB (by simp), g₁ nB (by simp), hnB]
  wram_exec [hP₁', hF₁, y₁pB, y₁nB]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 → r ≠ pF →
      r ≠ frontier → x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ rPa := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ rPl := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ rNl := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ rFr := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    subst hx₂
    wram_simp
  -- the restriction to `I_B`
  wram_call (RestrictPermW.exec (x₂.comap (rbk CM CQ (k15 CM CQ))) (w := w) (N := Ts.length)
      (f := F₁) (P := PB) (σ := factorPermF OM Ts gR h) (l := Lemma10.ibIdx OM OQ Ts gR)
      (Lemma10.nodup_ibIdx OM OQ Ts gR)
      (by show x₂.regs rFr = F₁; subst hx₂; wram_simp)
      (by show PermAt w x₂.mem (x₂.regs rPa) _ F₁
          rw [em₂, show x₂.regs rPa = P₁ by subst hx₂; wram_simp]; exact hFP)
      (by show x₂.regs rPl = PB; subst hx₂; wram_simp)
      (by show x₂.regs rNl = _; subst hx₂; wram_simp)
      (by show WordsAt x₂.mem PB _ F₁
          rw [em₂]; exact (hB.mono_mem m₁).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (rbk_injective CM CQ (k15 CM CQ)) with y₂ ⟨⟨hres₂, hI₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rRes = F₁ + Ts.length := hres₂
  have hfr₂' : y₂.regs rFr = F₁ + RestrictPermW.alloc Ts.length
      (Lemma10.ibIdx OM OQ Ts gR).length := hfr₂
  rw [hfr₂] at hI₂
  have k₂ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      y₂.regs r = x₂.regs r := fun r hr => hout₂ r fun q => rbk_ne CM CQ (k15 CM CQ) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂pA : y₂.regs pA = x.regs pA := by
    rw [k₂ pA (by simp), g₂ pA (by simp) (by simp) (by simp), k₁ pA (by simp), g₁ pA (by simp)]
  have hRAe : RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length =
      Ts.length + 1 + (Lemma10.ibIdx OM OQ Ts gR).length := rfl
  wram_exec [hres₂', hfr₂', y₂pA]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 → r ≠ pI →
      r ≠ frontier → x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ sPa := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ sPb := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ sFr := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    subst hx₃
    wram_simp
  have hAF := hA.1
  have hA₃ : PermAt w x₃.mem (x.regs pA) (altActionF OM OQ Ts gR h)
      (F₁ + RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length) := by
    rw [em₃]
    refine (hA.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₂ c (by omega), m₁ c hc]
  -- the sum of the two actions
  wram_call (SumPermW.exec (x₃.comap (rbk CM CQ (k14 CM CQ))) (w := w)
      (σ := altActionF OM OQ Ts gR h)
      (τ := Lemma10.restrictPerm (Lemma10.ibIdx OM OQ Ts gR) (Lemma10.nodup_ibIdx OM OQ Ts gR)
        (factorPermF OM Ts gR h))
      (f := F₁ + RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length)
      (by show x₃.regs sFr = _; subst hx₃; wram_simp)
      (by show PermAt w x₃.mem (x₃.regs sPa) _ _
          rw [show x₃.regs sPa = x.regs pA by subst hx₃; wram_simp]; exact hA₃)
      (by show PermAt w x₃.mem (x₃.regs sPb) _ _
          rw [em₃, show x₃.regs sPb = F₁ + Ts.length by subst hx₃; wram_simp]; exact hI₂)
      (hfit.of_le (by omega)))
    renamed (rbk_injective CM CQ (k14 CM CQ)) with y₃ ⟨⟨hres₃, hS₃, hfr₃, hmem₃, -, -⟩, hout₃⟩
  have hres₃' : y₃.regs sRes =
      F₁ + RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs sFr = v := ⟨_, rfl⟩
  have hfr₃' : F₃ = F₁ + RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length +
      SumPermW.alloc (altTotal OM OQ Ts gR) (Lemma10.ibIdx OM OQ Ts gR).length := by
    rw [← hF₃]; exact hfr₃
  have hS₃' : PermAt w y₃.mem
      (F₁ + RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length)
      (Lemma10.omegaPerm OM OQ Ts gR h) F₃ := by rw [← hF₃]; exact hS₃
  have k₃ : ∀ r : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), r.val < 32 →
      y₃.regs r = x₃.regs r := fun r hr => hout₃ r fun q => rbk_ne CM CQ (k14 CM CQ) q r hr
  have m₃ : ∀ c < F₁ + RestrictPermW.alloc Ts.length (Lemma10.ibIdx OM OQ Ts gR).length,
      y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  wram_exec [hres₃', hF₃]
  refine ⟨by unfold timeB; omega, ⟨fun i hi h₁ h₂ h₃ h₄ => ?_, by wram_simp; exact hS₃',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₃ i hi, g₃ i hi h₂ h₄, k₂ i hi, g₂ i hi h₁ h₄, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [m₃ c (by omega), m₂ c (by omega), m₁ c hc]

set_option maxHeartbeats 4000000 in
/-- **The action `ρ` of Lemma 10 on the word RAM** (refines `Lemma10.omegaPerm OM OQ Ts gR
(permOf3 g)` of `Algorithm/Lemma10F.lean` exactly). For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, the integer table of `g ∈ GL_d(ℤ)` at `pg` (`IntMatTableAt`, entries of at most `Lg`
digits), the factor generators `Ts` at `pT` (`PermListListAt`) and `gR` at `pR` (`PermListAt`),
every `Tsᵢ ++ gR` of at most `L` entries, the indices `I_B = ibIdx OM OQ Ts gR` at `PB` (a word
array, its length in `nB`), all below the frontier `f`, and `f + alloc CM CQ d |Ts| L` fitting a
word, the program computes `h = permOf3 g` (`PermOf3W`), the action `altActionF` on `Ω_A`
(`AltFactors3W.acCode`, calling the membership code `CM` and the [LST26] code `CQ` exactly as the
Level-F function calls the oracles), the factor permutation (`AltFactorsW.factorPerm`), its
restriction to `I_B` (`RestrictPermW`) and their sum (`SumPermW`), and leaves
`omegaPerm OM OQ Ts gR h` at the address in `res` (`PermAt`, fresh above `f`), within
`time CM CQ d |Ts| Lg L` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d f Lg L PB : ℕ}
    {g : GL (Fin d) ℤ} {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))}
    {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hpB : x.regs pB = PB) (hnB : x.regs nB = (Lemma10.ibIdx OM OQ Ts gR).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d Ts.length L)) :
    ∃ y, ExecWithin w (program CM CQ) x y (time CM CQ d Ts.length Lg L) ∧
      PermAt w y.mem (y.regs res) (Lemma10.omegaPerm OM OQ Ts gR (permOf3 g)) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc CM CQ d Ts.length L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 7 → y.regs i = x.regs i := by
  have hal : alloc CM CQ d Ts.length L = allocA CM CQ d Ts.length L +
      allocB CM CQ d Ts.length L := rfl
  obtain ⟨y₁, hy₁, p₁⟩ := stageA_exec CM CQ hw x (Lg := Lg) (L := L) hf hbeta hhalf hg hLg hTs hR
    hL (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  have q₁ : ∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 32 → i ≠ pH →
      i ≠ nN → i ≠ pA → i ≠ frontier → y₁.regs i = x.regs i := p₁.keep
  have hlo₁ := p₁.lo
  have hhi₁ := p₁.hi
  rw [hF₁] at hlo₁ hhi₁
  have hh₁ := p₁.hperm
  have hA₁ := p₁.act
  rw [hF₁] at hh₁ hA₁
  have m₁ := p₁.mem_lt
  obtain ⟨y₂, hy₂, p₂⟩ := stageB_exec CM CQ hw y₁ (L := L) (PB := PB) hF₁
    (by rw [q₁ beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
    (by rw [q₁ half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
    (by rw [q₁ pT (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact permListListAt_raise (hTs.mono_mem m₁) hlo₁)
    (by rw [q₁ pR (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact (hR.mono_mem m₁).mono hlo₁)
    hh₁ hA₁
    (by rw [q₁ pB (by simp) (by simp) (by simp) (by simp) (by simp), hpB])
    (by rw [q₁ nB (by simp) (by simp) (by simp) (by simp) (by simp), hnB])
    ((hB.mono_mem m₁).mono hlo₁) hL (hfit.of_le (by omega))
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.of_execWithin hy₂ ?_
  have hout := p₂.out
  have hrge := p₂.res_ge
  have hhi₂ := p₂.hi
  refine ⟨by unfold time; omega, hout, by omega, by omega, fun c hc => ?_, fun i hi => ?_⟩
  · rw [p₂.mem_lt c (by omega), m₁ c hc]
  · rw [p₂.keep i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      q₁ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]

/-- **The action `ρ` on renamed registers** (`exec` for the program run on the registers
chosen by an injective `gr`; the registers outside the image of `gr` keep their contents). -/
theorem exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r w : ℕ}
    (gr : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))) → Fin r) (hgr : gr.Injective)
    (hw : 2 ≤ w) (x : Data r) {d f Lg L PB : ℕ} {g : GL (Fin d) ℤ}
    {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))} {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs (gr pT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (gr pR)) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hpB : x.regs (gr pB) = PB) (hnB : x.regs (gr nB) = (Lemma10.ibIdx OM OQ Ts gR).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d Ts.length L)) :
    ∃ y, ExecWithin w ((program CM CQ).rename gr) x y (time CM CQ d Ts.length Lg L) ∧
      PermAt w y.mem (y.regs (gr res)) (Lemma10.omegaPerm OM OQ Ts gR (permOf3 g))
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc CM CQ d Ts.length L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 7 →
        y.regs (gr i) = x.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec CM CQ hw (x.comap gr) hf hbeta hhalf hg hLg hTs hR hL hpB
      hnB hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- **`ρ = rhoCore` of Lemma 10 on the word RAM**: `exec` for the factor generators
`factorsF P16 O15 O11 O6 S` of the socle of `G/R` and the radical generators
`radicalPerms P16 S` (Lemma 9, [KL90, P16(i)]); the program leaves
`Lemma10.rhoCore M P16 O15 O11 O6 OL S g` at the address in `res`. -/
theorem rhoCore_exec {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d f Lg L PB : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs pT) (Lemma10.factorsF P16 O15 O11 O6 S) f)
    (hR : PermListAt w x.mem (x.regs pR) (RadicalRemoval.radicalPerms P16 S) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hpB : x.regs pB = PB)
    (hnB : x.regs nB = (Lemma10.ibIdx OM OQ (Lemma10.factorsF P16 O15 O11 O6 S)
      (RadicalRemoval.radicalPerms P16 S)).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ (Lemma10.factorsF P16 O15 O11 O6 S)
      (RadicalRemoval.radicalPerms P16 S)).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L)) :
    ∃ y, ExecWithin w (program CM CQ) x y
        (time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L) ∧
      PermAt w y.mem (y.regs res) (Lemma10.rhoCore OM P16 O15 O11 O6 OQ S g)
        (y.regs frontier) ∧
      f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 7 → y.regs i = x.regs i :=
  exec CM CQ hw x hf hbeta hhalf hg hLg hTs hR hL hpB hnB hB hfit

/-- **`ρ = rhoF` of Lemma 10 on the word RAM** (`rhoF` is `rhoCore` with the degree written as
`(lemma10F …).m`). -/
theorem rhoF_exec {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + (32 + (96 + AltFactorsW.bk CM CQ)))) {d f Lg L PB : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs pT) (Lemma10.factorsF P16 O15 O11 O6 S) f)
    (hR : PermListAt w x.mem (x.regs pR) (RadicalRemoval.radicalPerms P16 S) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hpB : x.regs pB = PB)
    (hnB : x.regs nB = (Lemma10.ibIdx OM OQ (Lemma10.factorsF P16 O15 O11 O6 S)
      (RadicalRemoval.radicalPerms P16 S)).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ (Lemma10.factorsF P16 O15 O11 O6 S)
      (RadicalRemoval.radicalPerms P16 S)).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L)) :
    ∃ y, ExecWithin w (program CM CQ) x y
        (time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L) ∧
      PermAt w y.mem (y.regs res) (Lemma10.rhoF OM P16 O15 O11 O6 OQ S g)
        (y.regs frontier) ∧
      f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + (32 + (96 + AltFactorsW.bk CM CQ))), i.val < 7 → y.regs i = x.regs i :=
  exec CM CQ hw x hf hbeta hhalf hg hLg hTs hR hL hpB hnB hB hfit

end RhoW

/-! ### `IbIdxW`: the indices `I_B` -/

section IbF

open Algorithm Algorithm.AltFactors

/-- **`I_B` as numbers**: the indices `j < |Ts|` failing the alternating test, in increasing
order. -/
theorem ibIdx_map_val (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) :
    (Lemma10.ibIdx M O Ts gR).map Fin.val =
      (List.range Ts.length).filter (fun j => !altF_isAltNat M O Ts gR j) := by
  unfold Lemma10.ibIdx
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply, altF_isAltNat, dite_eq_left i.2]
  rfl

/-- An index fails the alternating test exactly when its block of `Ω_A` is empty (a passing
index has degree at least `7`). -/
theorem not_isAltNat_iff (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) {j : ℕ}
    (hj : j < Ts.length) :
    (!altF_isAltNat M O Ts gR j) = true ↔ altDeg M O Ts gR ⟨j, hj⟩ = 0 := by
  rw [altF_altDeg_eq]
  simp only [altF_isAltNat, dite_eq_left hj]
  by_cases h : isAltTest M O (Ts[j] ++ gR) gR = true
  · rw [ite_eq_left h, h]
    have h7 : 7 ≤ repDeg O (Ts[j] ++ gR) gR := by
      simp only [isAltTest, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    unfold repDeg at h7
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    omega
  · rw [ite_eq_right h]
    simp only [Bool.not_eq_true] at h
    simp [h]

end IbF

namespace IbIdxW

open Algorithm Algorithm.AltFactors AltFactorsW

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The bank of `AltFactorsW.altIdx`: register `j` is register `32 + j`. -/
def ab (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (j : Fin (96 + bk CM CQ)) :
    Fin (32 + (96 + bk CM CQ)) := ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem ab_injective (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (ab CM CQ).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [ab] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem ab_ne (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (j : Fin (96 + bk CM CQ))
    (i : Fin (32 + (96 + bk CM CQ))) (hi : i.val < 32) : ab CM CQ j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [ab] at this
  omega

section Regs

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- Input: the factor generators `Ts` (`PermListListAt`; preserved). -/
abbrev pT : Fin (32 + (96 + bk CM CQ)) := ⟨0, by omega⟩
/-- Input: the radical generators `gR` (`PermListAt`; preserved). -/
abbrev pR : Fin (32 + (96 + bk CM CQ)) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (32 + (96 + bk CM CQ)) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (96 + bk CM CQ)) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (96 + bk CM CQ)) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (96 + bk CM CQ)) := ⟨5, by omega⟩
/-- Output: the address of `I_B` (a word array). -/
abbrev res : Fin (32 + (96 + bk CM CQ)) := ⟨6, by omega⟩
/-- Output: `|I_B|`. -/
abbrev cnt : Fin (32 + (96 + bk CM CQ)) := ⟨7, by omega⟩
/-- Loop index. -/
abbrev jj : Fin (32 + (96 + bk CM CQ)) := ⟨8, by omega⟩
/-- `|Ts|`. -/
abbrev kk : Fin (32 + (96 + bk CM CQ)) := ⟨9, by omega⟩
/-- The table of degrees. -/
abbrev tab : Fin (32 + (96 + bk CM CQ)) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + (96 + bk CM CQ)) := ⟨11, by omega⟩
/-- Address scratch. -/
abbrev a : Fin (32 + (96 + bk CM CQ)) := ⟨12, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (96 + bk CM CQ)) := ⟨13, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + (96 + bk CM CQ)) := ⟨14, by omega⟩
/-- Bank register `AltFactorsW.pT`. -/
abbrev aT : Fin (32 + (96 + bk CM CQ)) := ⟨32, by omega⟩
/-- Bank register `AltFactorsW.pR`. -/
abbrev aR : Fin (32 + (96 + bk CM CQ)) := ⟨33, by omega⟩
/-- Bank register `AltFactorsW.nn`. -/
abbrev aN : Fin (32 + (96 + bk CM CQ)) := ⟨35, by omega⟩
/-- Bank register `AltFactorsW.beta`. -/
abbrev aBeta : Fin (32 + (96 + bk CM CQ)) := ⟨36, by omega⟩
/-- Bank register `AltFactorsW.half`. -/
abbrev aHalf : Fin (32 + (96 + bk CM CQ)) := ⟨37, by omega⟩
/-- Bank register `AltFactorsW.frontier`. -/
abbrev aFr : Fin (32 + (96 + bk CM CQ)) := ⟨51, by omega⟩
/-- Bank register `AltFactorsW.tab`. -/
abbrev aTab : Fin (32 + (96 + bk CM CQ)) := ⟨40, by omega⟩
/-- Bank register `AltFactorsW.kk`. -/
abbrev aKk : Fin (32 + (96 + bk CM CQ)) := ⟨41, by omega⟩

end Regs

/-- One index: appended to `I_B` when its degree is `0`. -/
def body (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := ram[
  t ← tab + jj; t ← *t;
  if t = zero then [ a ← res + cnt; *a ← jj; cnt ← cnt + one ] else [ t ← t ];
  jj ← jj + one ]

/-- All indices. -/
def loop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := .loop (.lt jj kk) (body CM CQ)

/-- **The indices `I_B`** (refines `Lemma10.ibIdx`): the degrees by `AltFactorsW.altIdx`, then the
indices of degree `0`. -/
def program (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := ram[
  one ← #1; zero ← #0;
  aT ← pT; aR ← pR; aN ← nn; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪(altIdx CM CQ).rename (ab CM CQ)⟫; tab ← aTab; kk ← aKk; frontier ← aFr;
  res ← frontier; cnt ← #0; jj ← #0; ⟪loop CM CQ⟫; frontier ← res + cnt ]

/-- The instruction bound, for degree `N`, `k` factors whose lists `Tsᵢ ++ gR` have at most `L`
entries. -/
def time (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N k L : ℕ) : ℕ :=
  altIdxTime CM CQ N k L + 10 * k + 30

/-- The cells allocated. -/
def alloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N k L : ℕ) : ℕ :=
  altIdxAlloc CM CQ N k L + k

set_option maxHeartbeats 8000000 in
/-- **The indices `I_B` on the word RAM** (refines `Lemma10.ibIdx OM OQ Ts gR` exactly). With the
factor generators `Ts` at `pT` (`PermListListAt`) and `gR` at `pR` (`PermListAt`) of degree `N`
(in `nn`) below the frontier `f`, every `Tsᵢ ++ gR` of at most `L` entries, the radix in `beta`,
`w / 2` in `half`, `w ≥ 2`, and `f + alloc CM CQ N |Ts| L` fitting a word, the program runs
`AltFactorsW.altIdx` (the alternating test of every factor, through the membership code `CM` and
the [LST26] code `CQ`) and writes the indices of `I_B` (those of degree `0`) at the address left
in `res` (`WordsAt`), their number in `cnt`, within `time CM CQ N |Ts| L` instructions. Memory
below `f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (96 + bk CM CQ))) {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + alloc CM CQ N Ts.length L)) :
    ∃ y, ExecWithin w (program CM CQ) x y (time CM CQ N Ts.length L) ∧
      WordsAt y.mem (y.regs res) ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) (y.regs frontier) ∧
      y.regs cnt = (Lemma10.ibIdx OM OQ Ts gR).length ∧ f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc CM CQ N Ts.length L ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + (96 + bk CM CQ)), i.val < 5 → y.regs i = x.regs i := by
  have hal : alloc CM CQ N Ts.length L = altIdxAlloc CM CQ N Ts.length L + Ts.length := rfl
  have hAA : 3 * Ts.length + 3 ≤ altIdxAlloc CM CQ N Ts.length L := by
    unfold altIdxAlloc; omega
  have f₁ : Fits w 1 := fits_one (by omega)
  have f₀ : Fits w 0 := fits_zero w
  unfold program
  wram_exec [hf, hn, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → r ≠ one → r ≠ zero →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ aT := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ aR := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ aN := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₄ : r ≠ aBeta := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₅ : r ≠ aHalf := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    have n₆ : r ≠ aFr := Fin.ne_of_val_ne (by show r.val ≠ 51; omega)
    subst hx₁
    wram_simp
  wram_call (altIdx_exec (OM := OM) (OQ := OQ) CM CQ hw (x₁.comap (ab CM CQ)) (N := N) (f := f)
      (L := L) (Ts := Ts) (gR := gR)
      (by show x₁.regs aFr = f; subst hx₁; wram_simp)
      (by show x₁.regs aN = N; subst hx₁; wram_simp)
      (by show x₁.regs aBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs aHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListListAt w x₁.mem (x₁.regs aT) Ts f
          rw [em₁, show x₁.regs aT = x.regs pT by subst hx₁; wram_simp]; exact hT)
      (by show PermListAt w x₁.mem (x₁.regs aR) gR f
          rw [em₁, show x₁.regs aR = x.regs pR by subst hx₁; wram_simp]; exact hR)
      hL (hfit.of_le (by omega)))
    renamed (ab_injective CM CQ) with y₁
      ⟨⟨hdeg₁, -, -, -, hfr₁, hmem₁, htab₁, hkk₁, -, -, -⟩, hout₁⟩
  have hfr₁' : y₁.regs aFr = f + 3 * Ts.length + 2 := hfr₁
  have htab₁' : y₁.regs aTab = f := htab₁
  have hkk₁' : y₁.regs aKk = Ts.length := hkk₁
  have k₁ : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => ab_ne CM CQ q r hr
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hx₁; wram_simp
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hx₁; wram_simp
  set R := f + 3 * Ts.length + 2 with hR'
  wram_exec [hfr₁', htab₁', hkk₁']
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hj₂ : y₂.regs jj = 0 := by subst hy₂; wram_simp
  set q : ℕ → Bool := fun j => !altF_isAltNat OM OQ Ts gR j with hq
  obtain ⟨y₃, hy₃, ⟨c₁, c₂, c₃, c₄, c₅, ccnt, cmem, cval⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := jj) (limit := kk) (body := body CM CQ)
      (N := Ts.length) (T := 8)
      (fun j y => y.regs tab = f ∧ y.regs res = R ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
        (∀ r : Fin (32 + (96 + bk CM CQ)), r ≠ jj → r ≠ t → r ≠ a → r ≠ cnt →
          y.regs r = y₂.regs r) ∧
        y.regs cnt = ((List.range j).filter q).length ∧
        (∀ c, (c < R ∨ R + ((List.range j).filter q).length ≤ c) → y.mem c = y₁.mem c) ∧
        ∀ i < ((List.range j).filter q).length,
          y.mem (R + i) = ((List.range j).filter q).getD i 0)
      (fun y hy => by
        rw [hy.2.2.2.2.1 kk (by simp) (by simp) (by simp) (by simp)]; subst hy₂
        wram_simp)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, hc, hmem, hval⟩ := hy
        obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
        rw [hj] at hc hmem hval hlt ⊢
        have hdj : y.mem (f + j) = altDeg OM OQ Ts gR ⟨j, hlt⟩ := by
          rw [hmem _ (Or.inl (by omega))]
          exact hdeg₁ ⟨j, hlt⟩
        have hstep := altF_filter_range_succ q j
        have hlenle : ((List.range j).filter q).length ≤ j := by
          have := List.length_filter_le q (List.range j)
          rwa [List.length_range] at this
        have fa : Fits w (f + j) := hfit.of_le (by omega)
        have fc : Fits w (j + 1) := hfit.of_le (by omega)
        have fr : Fits w (R + ((List.range j).filter q).length) := hfit.of_le (by omega)
        have fr1 : Fits w (((List.range j).filter q).length + 1) := hfit.of_le (by omega)
        by_cases hz : altDeg OM OQ Ts gR ⟨j, hlt⟩ = 0
        · have hqj : q j = true := (not_isAltNat_iff OM OQ Ts gR hlt).2 hz
          rw [ite_eq_left hqj] at hstep
          unfold body
          wram_exec [h₁, hj, hdj, hz, h₄, h₂, hc, h₃]
          refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
            fun r hr₁ hr₂ hr₃ hr₄ => ?_, ?_, fun c hcR => ?_, fun i hi => ?_⟩, by wram_simp [h₃]⟩
          · wram_simp
            exact h₅ r hr₁ hr₂ hr₃ hr₄
          · wram_simp
            rw [hstep, List.length_append, List.length_singleton]
          · rw [hstep, List.length_append, List.length_singleton] at hcR
            have : c ≠ R + ((List.range j).filter q).length := by omega
            wram_simp
            exact hmem c (by omega)
          · rw [hstep, List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            · have : R + i ≠ R + ((List.range j).filter q).length := by omega
              wram_simp
              rw [hval i hi, hstep, List.getD_append _ _ _ _ hi]
            · wram_simp
              rw [hstep, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
              rfl
        · have hqj : ¬ q j = true := fun h => hz ((not_isAltNat_iff OM OQ Ts gR hlt).1 h)
          rw [ite_eq_right hqj, List.append_nil] at hstep
          have fd : Fits w (altDeg OM OQ Ts gR ⟨j, hlt⟩) := by
            have := altDeg_le (OM := OM) CQ hL ⟨j, hlt⟩
            exact hfit.of_le (by rw [hal]; unfold altIdxAlloc; omega)
          unfold body
          wram_exec [h₁, hj, hdj, h₄, h₃]
          refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
            fun r hr₁ hr₂ hr₃ hr₄ => ?_, ?_, fun c hcR => ?_, fun i hi => ?_⟩, by wram_simp [h₃]⟩
          · wram_simp
            exact h₅ r hr₁ hr₂ hr₃ hr₄
          · wram_simp
            rw [hstep, hc]
          · rw [hstep] at hcR
            wram_simp
            exact hmem c hcR
          · rw [hstep] at hi ⊢
            wram_simp
            exact hval i hi)
      (by rw [hj₂]; exact Nat.zero_le _)
      (by
        rw [hj₂]
        refine ⟨by subst hy₂; wram_simp, by subst hy₂; wram_simp, by subst hy₂; wram_simp [y₁one],
          by subst hy₂; wram_simp [y₁zero], fun r _ _ _ _ => rfl, by subst hy₂; wram_simp; rfl,
          fun c _ => by rw [em₂], fun i hi => absurd hi (by simp)⟩)
  rw [hj₂, Nat.sub_zero] at hy₃
  refine WP.of_execWithin hy₃ ?_
  have hIB := ibIdx_map_val OM OQ Ts gR
  have hlenIB : ((List.range Ts.length).filter q).length = (Lemma10.ibIdx OM OQ Ts gR).length := by
    rw [← List.length_map (f := Fin.val), hIB]
  have hlenle : (Lemma10.ibIdx OM OQ Ts gR).length ≤ Ts.length := by
    unfold Lemma10.ibIdx
    exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  rw [hlenIB] at ccnt cmem cval
  have fF : Fits w (R + (Lemma10.ibIdx OM OQ Ts gR).length) := hfit.of_le (by omega)
  wram_exec [c₂, ccnt]
  refine ⟨by unfold time; omega, ⟨by wram_simp [c₂]; simp, fun i hi => ?_⟩, by wram_simp [ccnt],
    by wram_simp [c₂]; omega, by wram_simp; omega, fun c hc => ?_, fun i hi => ?_⟩
  · wram_simp [c₂]
    rw [List.length_map] at hi
    rw [cval i hi, ← hIB]
  · wram_simp
    rw [cmem c (Or.inl (by omega)), m₁ c hc]
  · wram_simp
    rw [c₅ i (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
    subst hy₂
    have n₁ : i ≠ tab := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : i ≠ cnt := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : i ≠ jj := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₁ i (by omega), g₁ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]

/-- `IbIdxW.exec` on renamed registers. -/
theorem exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r w : ℕ}
    (gr : Fin (32 + (96 + bk CM CQ)) → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r)
    {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = N)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hT : PermListListAt w x.mem (x.regs (gr pT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (gr pR)) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + alloc CM CQ N Ts.length L)) :
    ∃ y, ExecWithin w ((program CM CQ).rename gr) x y (time CM CQ N Ts.length L) ∧
      WordsAt y.mem (y.regs (gr res)) ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val)
        (y.regs (gr frontier)) ∧
      y.regs (gr cnt) = (Lemma10.ibIdx OM OQ Ts gR).length ∧ f ≤ y.regs (gr res) ∧
      y.regs (gr frontier) ≤ f + alloc CM CQ N Ts.length L ∧ (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + (96 + bk CM CQ)), i.val < 5 → y.regs (gr i) = x.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec CM CQ hw (x.comap gr) hf hn hbeta hhalf hT hR hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IbIdxW

end RemoveRadicalW

end SingleExponentialLIP.WordRAM
