import ShortestVectorLIP.WordRAM.IQS.WongWChain
import ShortestVectorLIP.WordRAM.IQS.BlowupMulVec
import ShortestVectorLIP.WordRAM.IQS.FinderW

/-!
# [IQS18] on the word RAM: products of a list by members of a blow-up family

The spanning lists of the second Wong sequence and of the path maps of the rank increment ([IQS17] Algorithm 2, lines 5
and 9; `wongNextSpan`, `pathMapGens`) are products `Aᵢ v` of the vectors `v` of a list `U` by members `Aᵢ` of the blow-up
family `A = blowup B d`: for the members `zs` (a list of indices), the list
`zs.flatMap (fun z => U.map (fun u => blowup B d z *ᵥ u))`, the products by `zs[0]` first. For the Wong sequence `zs` is
the enumeration of all members (`FinEnum.toList`), for a path map it is one member. This module computes it on the word
RAM. It proves no numbered lemma of the paper.

## The program (`MapMulW`, 147 registers)

The members are given by their index words `FinEnum.equiv z` (the format of `CsListAt`) in a word array. For
`e < |zs| · |U|`: `BlowupMulVecW` (bank `0, …, 127`) on the member `zs[e / |U|]` and the vector `U[e % |U|]`, and the
address of the product in a new record of a chain (`ChainOf`) at the frontier; then `ChainListW` (bank `0, …, 11`).

## Costs

For `B` of `m × n` matrices, `N` members, a list of `l` vectors and entries of `B` and `U` of at most `K` bits:
`time m n d N l K = N l (BlowupMulVecW.time m n d K K + 24) + ChainListW.time (N l) + 20` and
`alloc m n d N l K = N l (BlowupMulVecW.alloc m n d K K + 2) + ChainListW.alloc (N l) + m d + N l + 1`.

## Main results

* `flatMap_map_length`, `flatMap_map_getElem?`: the layout of the list.
* `MapMulW.exec`, `MapMulW.exec_rename`, `time_mono`, `alloc_mono`, `time_le`, `alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-! ### The layout of the list -/

section Layout

variable {γ δ ε : Type*}

/-- The list of the products of `U` by the members `zs` has `|zs| · |U|` entries. -/
theorem flatMap_map_length (zs : List γ) (U : List δ) (g : γ → δ → ε) :
    (zs.flatMap fun z => U.map (g z)).length = zs.length * U.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul]
    omega

/-- **Entry `e` of the list of products** is the product of the member `zs[e / |U|]` and the vector `U[e % |U|]`. -/
theorem flatMap_map_getElem? (U : List δ) (g : γ → δ → ε) (hU : 0 < U.length) :
    ∀ (zs : List γ) (e : ℕ), (zs.flatMap fun z => U.map (g z))[e]? =
      (zs[e / U.length]?).bind fun z => (U[e % U.length]?).map (g z)
  | [], e => by simp
  | z :: zs, e => by
    rw [List.flatMap_cons, List.getElem?_append]
    by_cases he : e < U.length
    · rw [List.length_map, ite_eq_left he (h := inferInstance), List.getElem?_map, Nat.div_eq_of_lt he,
        Nat.mod_eq_of_lt he, List.getElem?_cons_zero, Option.bind_some]
    · rw [List.length_map, ite_eq_right he (h := inferInstance), flatMap_map_getElem? U g hU zs (e - U.length)]
      have h₁ : e / U.length = (e - U.length) / U.length + 1 := by
        rw [Nat.div_eq_sub_div hU (by omega)]
      have h₂ : e % U.length = (e - U.length) % U.length := Nat.mod_eq_sub_mod (by omega)
      rw [h₁, h₂, List.getElem?_cons_succ]

/-- Entry `e` of the list of products, as an element. -/
theorem flatMap_map_getElem (U : List δ) (g : γ → δ → ε) (zs : List γ) {e : ℕ}
    (he : e < (zs.flatMap fun z => U.map (g z)).length) (h₂ : e / U.length < zs.length)
    (h₃ : e % U.length < U.length) :
    (zs.flatMap fun z => U.map (g z))[e] = g zs[e / U.length] U[e % U.length] := by
  have hU : 0 < U.length := by omega
  have h := flatMap_map_getElem? U g hU zs e
  rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem h₂, Option.bind_some, List.getElem?_eq_getElem h₃,
    Option.map_some] at h
  exact Option.some.inj h

end Layout

namespace MapMulW

/-! ### Registers and program -/

/-- `BlowupMulVecW` input `pB` (bank register). -/
abbrev bPb : Fin 147 := 103
/-- `BlowupMulVecW` input `pV` (bank register). -/
abbrev bPv : Fin 147 := 104
/-- `BlowupMulVecW` input `cz` (bank register). -/
abbrev bCz : Fin 147 := 105
/-- `BlowupMulVecW` input `dd` (bank register). -/
abbrev bDd : Fin 147 := 106
/-- `BlowupMulVecW` radix (bank register). -/
abbrev bBeta : Fin 147 := 107
/-- `BlowupMulVecW` half width (bank register). -/
abbrev bHalf : Fin 147 := 108
/-- `BlowupMulVecW` frontier (bank register). -/
abbrev bFrontier : Fin 147 := 109
/-- `BlowupMulVecW` output (bank register). -/
abbrev bRes : Fin 147 := 110
/-- `ChainListW` input `hd` (bank register). -/
abbrev cHd : Fin 147 := 0
/-- `ChainListW` input `nn` (bank register). -/
abbrev cNn : Fin 147 := 1
/-- `ChainListW` input `kk` (bank register). -/
abbrev cKk : Fin 147 := 2
/-- `ChainListW` frontier (bank register). -/
abbrev cFrontier : Fin 147 := 3
/-- `ChainListW` output (bank register). -/
abbrev cRes : Fin 147 := 4
/-- Input: the family `B` (`RatFamAt`; preserved). -/
abbrev pb : Fin 147 := 128
/-- Input: the blow-up size `d` (preserved). -/
abbrev dd : Fin 147 := 129
/-- Input: the list `U` (`FVecListAt`; preserved). -/
abbrev pu : Fin 147 := 130
/-- Input: the address of the word array of the index words of the members `zs` (preserved). -/
abbrev pz : Fin 147 := 131
/-- Input: the number `|zs|` of members (preserved). -/
abbrev nz : Fin 147 := 132
/-- The radix (preserved). -/
abbrev beta : Fin 147 := 133
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 147 := 134
/-- The frontier. -/
abbrev frontier : Fin 147 := 135
/-- Output: the address of the list of products (`FVecListAt`). -/
abbrev res : Fin 147 := 136
/-- Constant one. -/
abbrev one : Fin 147 := 137
/-- Constant two. -/
abbrev two : Fin 147 := 138
/-- `|U|`. -/
abbrev nl : Fin 147 := 139
/-- `|zs| · |U|`. -/
abbrev ntot : Fin 147 := 140
/-- The newest record of the chain. -/
abbrev hd : Fin 147 := 141
/-- The loop index `e`. -/
abbrev ee : Fin 147 := 142
/-- Scratch. -/
abbrev t : Fin 147 := 143
/-- Scratch. -/
abbrev s : Fin 147 := 144
/-- The second cell of a new record. -/
abbrev rec : Fin 147 := 145
/-- The length `m d` of the products. -/
abbrev md : Fin 147 := 146

/-- Product `e`: `BlowupMulVecW` on the member `zs[e / |U|]` and the vector `U[e % |U|]`, and a new record with the
address of the product. -/
def body : Code .standard 147 := ram[
  t ← ee / nl; t ← pz + t; t ← *t;
  s ← ee % nl; s ← pu + s; s ← s + two; s ← *s;
  bPb ← pb; bPv ← s; bCz ← t; bDd ← dd; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BlowupMulVecW.program.rename (natBank (by norm_num))⟫;
  s ← bRes; t ← bFrontier;
  *t ← s; rec ← t + one; *rec ← hd; hd ← t; frontier ← rec + one; ee ← ee + one ]

/-- **The products of `U` by the members `zs` on the word RAM**: the chain of the products, then its list. -/
def program : Code .standard 147 := ram[
  one ← #1; two ← #2; nl ← *pu; ntot ← nz * nl;
  t ← pb + one; md ← *t; md ← md * dd;
  hd ← #0; ee ← #0;
  while ee < ntot do [ ⟪body⟫ ];
  cHd ← hd; cNn ← ntot; cKk ← md; cFrontier ← frontier;
  ⟪ChainListW.program.rename (natBank (by norm_num))⟫;
  res ← cRes; frontier ← cFrontier ]

/-! ### Costs -/

/-- The instruction bound, for `m × n` matrices, `N` members, `l` vectors and entries of at most `K` bits. -/
def time (m n d N l K : ℕ) : ℕ := N * l * (BlowupMulVecW.time m n d K K + 24) + ChainListW.time (N * l) + 20

/-- The cells allocated at the frontier. -/
def alloc (m n d N l K : ℕ) : ℕ :=
  N * l * (BlowupMulVecW.alloc m n d K K + 2) + ChainListW.alloc (N * l) + m * d + N * l + 1

/-- `time` is monotone. -/
theorem time_mono {m m' n n' d d' N N' l l' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hN : N ≤ N')
    (hl : l ≤ l') (hK : K ≤ K') : time m n d N l K ≤ time m' n' d' N' l' K' := by
  unfold time
  have h₁ := BlowupMulVecW.time_mono hm hn hd hK hK
  have h₂ : N * l ≤ N' * l' := Nat.mul_le_mul hN hl
  have h₃ := Nat.mul_le_mul h₂ (show BlowupMulVecW.time m n d K K + 24 ≤ BlowupMulVecW.time m' n' d' K' K' + 24 by
    omega)
  have h₄ := ChainListW.time_mono h₂
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' d d' N N' l l' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hN : N ≤ N')
    (hl : l ≤ l') (hK : K ≤ K') : alloc m n d N l K ≤ alloc m' n' d' N' l' K' := by
  unfold alloc
  have h₁ := BlowupMulVecW.alloc_mono hm hn hd hK hK
  have h₂ : N * l ≤ N' * l' := Nat.mul_le_mul hN hl
  have h₃ := Nat.mul_le_mul h₂ (show BlowupMulVecW.alloc m n d K K + 2 ≤ BlowupMulVecW.alloc m' n' d' K' K' + 2 by
    omega)
  have h₄ := ChainListW.alloc_mono h₂
  have h₅ : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  omega

/-- **Closed form of `time`**: `time m n d N l K ≤ 40140 (N + 1) (l + 1) (m + 1) (n + 1)³ (d + 1) (K + 1)³`. -/
theorem time_le (m n d N l K : ℕ) :
    time m n d N l K ≤ 40140 * (N + 1) * (l + 1) * (m + 1) * (n + 1) ^ 3 * (d + 1) * (K + 1) ^ 3 := by
  have h := BlowupMulVecW.time_le m n d K K
  obtain ⟨Z, hZ⟩ : ∃ Z, (m + 1) * (n + 1) ^ 3 * (d + 1) * (K + 1) ^ 3 = Z := ⟨_, rfl⟩
  have e₁ : (m + 1) * (n + 1) ^ 3 * (d + 1) * (K + 1) * (K + 1) ^ 2 = Z := by rw [← hZ]; ring
  rw [e₁] at h
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, N * l = Q := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, (N + 1) * (l + 1) = P := ⟨_, rfl⟩
  have hQP : Q + 1 ≤ P := by rw [← hQ, ← hP]; nlinarith
  have e₂ : 40140 * (N + 1) * (l + 1) * (m + 1) * (n + 1) ^ 3 * (d + 1) * (K + 1) ^ 3 = 40140 * (P * Z) := by
    rw [← hZ, ← hP]; ring
  unfold time ChainListW.time
  rw [e₂, hQ]
  have h₂ : Q * (BlowupMulVecW.time m n d K K + 24) ≤ Q * (40098 * Z) := Nat.mul_le_mul_left _ (by omega)
  have h₃ : (Q + 1) * Z ≤ P * Z := Nat.mul_le_mul_right _ hQP
  have h₄ : Q ≤ Q * Z := Nat.le_mul_of_pos_right _ hZ1
  have e₃ : Q * (40098 * Z) = 40098 * (Q * Z) := by ring
  have e₄ : (Q + 1) * Z = Q * Z + Z := by ring
  omega

/-- **Closed form of `alloc`**: `alloc m n d N l K ≤ 1020 (N + 1) (l + 1) (m + 1) (n + 1)³ (d + 1)² (K + 1)²`. -/
theorem alloc_le (m n d N l K : ℕ) :
    alloc m n d N l K ≤ 1020 * (N + 1) * (l + 1) * (m + 1) * (n + 1) ^ 3 * (d + 1) ^ 2 * (K + 1) ^ 2 := by
  have h := BlowupMulVecW.alloc_le m n d K K
  obtain ⟨Z, hZ⟩ : ∃ Z, (m + 1) * (n + 1) ^ 3 * (d + 1) ^ 2 * (K + 1) ^ 2 = Z := ⟨_, rfl⟩
  have e₁ : (m + 1) * (n + 1) ^ 3 * (d + 1) ^ 2 * (K + 1) * (K + 1) = Z := by rw [← hZ]; ring
  rw [e₁] at h
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmd : m * d ≤ Z := by
    obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 3 * (K + 1) ^ 2 = X := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : Z = (m + 1) * (d + 1) ^ 2 * X := by rw [← hZ, ← hX]; ring
    have h₁ : m * d ≤ (m + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (by omega) (by nlinarith)
    have h₂ : (m + 1) * (d + 1) ^ 2 ≤ (m + 1) * (d + 1) ^ 2 * X := Nat.le_mul_of_pos_right _ hX1
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q, N * l = Q := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, (N + 1) * (l + 1) = P := ⟨_, rfl⟩
  have hQP : Q + 1 ≤ P := by rw [← hQ, ← hP]; nlinarith
  have e₂ : 1020 * (N + 1) * (l + 1) * (m + 1) * (n + 1) ^ 3 * (d + 1) ^ 2 * (K + 1) ^ 2 = 1020 * (P * Z) := by
    rw [← hZ, ← hP]; ring
  unfold alloc ChainListW.alloc
  rw [e₂, hQ]
  have h₂ : Q * (BlowupMulVecW.alloc m n d K K + 2) ≤ Q * (1013 * Z) := Nat.mul_le_mul_left _ (by omega)
  have h₃ : (Q + 1) * Z ≤ P * Z := Nat.mul_le_mul_right _ hQP
  have h₄ : Q ≤ Q * Z := Nat.le_mul_of_pos_right _ hZ1
  have e₃ : Q * (1013 * Z) = 1013 * (Q * Z) := by ring
  have e₄ : (Q + 1) * Z = Q * Z + Z := by ring
  omega

/-! ### One product -/

variable {p m n d : ℕ}

/-- The invariant of the loop after `e` products, from the data `y₀` at its start (frontier `f`): the registers `128, …`
other than the frontier, the chain head, the index and the scratch, the frontier, the chain of the first `e` products
(newest first), and the memory below `f`. -/
def Inv (w : ℕ) (y₀ : Data 147) (S : List (Fin m × Fin d → ℚ)) (f A : ℕ) (e : ℕ) (y : Data 147) : Prop :=
  (∀ q : Fin 147, 128 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ ee → q ≠ t → q ≠ s → q ≠ rec → y.regs q = y₀.regs q) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + e * A ∧
    ChainOf (FVecP w) y.mem (y.regs hd) (S.take e).reverse (y.regs frontier) ∧ (∀ a < f, y.mem a = y₀.mem a)

/-- One more entry in the chain. -/
theorem take_succ_reverse {γ : Type*} (S : List γ) {e : ℕ} (he : e < S.length) :
    (S.take (e + 1)).reverse = S[e] :: (S.take e).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem he, Option.toList_some, List.reverse_append]
  rfl

set_option maxHeartbeats 2000000 in
/-- **One product.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 147) {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {zs : List (Fin p × Fin d × Fin d)} {U : List (Fin n × Fin d → ℚ)} {K f PB PU PZ : ℕ}
    (r_pb : y₀.regs pb = PB) (r_dd : y₀.regs dd = d) (r_pu : y₀.regs pu = PU) (r_pz : y₀.regs pz = PZ)
    (r_nl : y₀.regs nl = U.length) (r_one : y₀.regs one = 1) (r_two : y₀.regs two = 2)
    (r_beta : y₀.regs beta = radix w) (r_half : y₀.regs half = w / 2)
    (hB : RatFamAt w y₀.mem PB B f) (hU : FVecListAt w y₀.mem PU U f)
    (hzs : ∀ (t : ℕ) (ht : t < zs.length), y₀.mem (PZ + t) = FinEnum.equiv zs[t]) (hzf : PZ + zs.length ≤ f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hUb : ∀ u ∈ U, ∀ j, ratBits (u j) ≤ K)
    (hfit : Fits w (f + zs.length * U.length * (BlowupMulVecW.alloc m n d K K + 2))) (y : Data 147)
    (hy : Inv w y₀ (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) f (BlowupMulVecW.alloc m n d K K + 2)
      (y.regs ee) y)
    (hlt : y.regs ee < zs.length * U.length) :
    ∃ z, ExecWithin w body y z (BlowupMulVecW.time m n d K K + 22) ∧
      Inv w y₀ (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) f (BlowupMulVecW.alloc m n d K K + 2)
        (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hch, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ h, y.regs hd = h := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hch
  rw [hH] at hch
  set A := BlowupMulVecW.alloc m n d K K with hA
  have hAt : F + A + 2 ≤ f + zs.length * U.length * (A + 2) := by
    have : (e + 1) * (A + 2) ≤ zs.length * U.length * (A + 2) := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  have hUpos : 0 < U.length := by
    rcases Nat.eq_zero_or_pos U.length with h | h
    · rw [h, Nat.mul_zero] at hlt; omega
    · exact h
  have hq : e / U.length < zs.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  have hr : e % U.length < U.length := Nat.mod_lt _ hUpos
  have hSl : e < (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u).length := by
    rw [flatMap_map_length]; exact hlt
  have g : ∀ q : Fin 147, 128 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ ee → q ≠ t → q ≠ s → q ≠ rec →
      y.regs q = y₀.regs q := hregs
  have s_pb : y.regs pb = PB := by rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_pb]
  have s_dd : y.regs dd = d := by rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_dd]
  have s_pu : y.regs pu = PU := by rw [g pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_pu]
  have s_pz : y.regs pz = PZ := by rw [g pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_pz]
  have s_nl : y.regs nl = U.length := by rw [g nl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_nl]
  have s_one : y.regs one = 1 := by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_one]
  have s_two : y.regs two = 2 := by rw [g two (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_two]
  have s_beta : y.regs beta = radix w := by rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by rw [g half (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_half]
  have hPU : PU + 1 + U.length < f := hU.1
  have hcz : y.mem (PZ + e / U.length) = FinEnum.equiv zs[e / U.length] := by
    rw [hmem _ (by omega)]; exact hzs _ hq
  have hcu : y.mem (PU + e % U.length + 2) = y₀.mem (PU + 2 + e % U.length) := by
    rw [hmem _ (by omega)]; ring_nf
  have hv : FVecAt w y.mem (y₀.mem (PU + 2 + e % U.length)) (U.get ⟨e % U.length, hr⟩) F :=
    ((hU.2.2.2 ⟨e % U.length, hr⟩).mono_mem hmem).mono hF0
  have hBF : RatFamAt w y.mem PB B F := (hB.mono_mem hmem).mono hF0
  have hf₁ : Fits w (e / U.length) := hfit.of_le (by have := Nat.div_le_self e U.length; omega)
  have hf₂ : Fits w (PZ + e / U.length) := hfit.of_le (by omega)
  have hf₃ : Fits w (e % U.length) := hfit.of_le (by omega)
  have hf₄ : Fits w (PU + e % U.length) := hfit.of_le (by omega)
  have hf₅ : Fits w (PU + e % U.length + 2) := hfit.of_le (by omega)
  unfold body
  wram_exec [he, s_nl, s_pz, hcz, s_pu, s_two, hcu, s_pb, s_dd, s_beta, s_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (BlowupMulVecW.exec hw (x₁.comap (natBank (k := 128) (n := 147) (by norm_num))) (B := B)
    (z := zs[e / U.length]) (v := U.get ⟨e % U.length, hr⟩) (β := K) (ℓ := K) (f := F) (PB := PB)
    (PV := y₀.mem (PU + 2 + e % U.length))
    (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [s_beta])
    (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp [s_half])
    (by show x₁.regs bFrontier = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs bPb = PB; subst hx₁; wram_simp [s_pb])
    (by show x₁.regs bPv = _; subst hx₁; wram_simp)
    (by show x₁.regs bCz = _; subst hx₁; wram_simp)
    (by show x₁.regs bDd = d; subst hx₁; wram_simp [s_dd])
    (by show RatFamAt w x₁.mem PB B F; rw [em₁]; exact hBF)
    (by show FVecAt w x₁.mem _ _ F; rw [em₁]; exact hv)
    (fun a b => hBb _ a b) (fun a b => (iqs_ratDigits_le_ratBits hw _).trans (hBb _ a b))
    (fun j => hUb _ (List.get_mem _ _) j) (fun j => (iqs_ratDigits_le_ratBits hw _).trans (hUb _ (List.get_mem _ _) j))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hprod₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs bFrontier = F' := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ p, y₁.regs bRes = p := ⟨_, rfl⟩
  have hprod₁' : FVecAt w y₁.mem P₁ (blowup B d zs[e / U.length] *ᵥ U.get ⟨e % U.length, hr⟩) F₁ := by
    rw [← hP₁, ← hF₁]; exact hprod₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + A := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 147, 128 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have t_one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [s_one]
  have t_ee : y₁.regs ee = e := by rw [k₁ ee (by decide)]; subst hx₁; wram_simp [he]
  have t_hd : y₁.regs hd = H := by rw [k₁ hd (by decide)]; subst hx₁; wram_simp [hH]
  have kr : ∀ q : Fin 147, 128 ≤ q.val → q ≠ t → q ≠ s → y₁.regs q = y.regs q := fun q hq n₁ n₂ => by
    rw [k₁ q hq]
    have m₁ : q ≠ bPb := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ bPv := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ bCz := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ bDd := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ bBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ bHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ bFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hmy : ∀ a < f, y₁.mem a = y₀.mem a := fun a ha => by rw [hmem₁ a (by omega), em₁, hmem a ha]
  have hch₁ : ChainOf (FVecP w) y₁.mem H
      ((zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u).take e).reverse F₁ :=
    ((hch.mono_mem_vec fun a ha => by rw [hmem₁ a ha, em₁]).mono_vec hlo₁')
  have hf₆ : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  have hNl : zs.length * U.length ≤ zs.length * U.length * (A + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hf₈ : Fits w (e + 1) := hfit.of_le (by omega)
  have hpush := ChainOf.push_vec (r := P₁) hch₁ hprod₁'
  have hentry : (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u)[e] =
      blowup B d zs[e / U.length] *ᵥ U.get ⟨e % U.length, hr⟩ :=
    flatMap_map_getElem U (fun z u => blowup B d z *ᵥ u) zs hSl hq hr
  rw [← hentry, ← take_succ_reverse _ hSl] at hpush
  wram_exec [hP₁, hF₁, t_one, t_hd, t_ee]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp; omega, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [kr q h₁ h₅ h₆]
    exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · wram_simp
    have : (e + 1) * (A + 2) = e * (A + 2) + (A + 2) := Nat.succ_mul e (A + 2)
    omega
  · wram_simp
    exact hpush
  · wram_simp
    exact hmy a ha

/-! ### The program -/

set_option maxHeartbeats 2000000 in
/-- **The products of a list by members of a blow-up family on the word RAM.** For `w ≥ 2`, a family `B` of `p`
rational `m × n` matrices at `pb` (`RatFamAt`), a list `U` of vectors `Fin n × Fin d → ℚ` at `pu` (`FVecListAt`), and a
word array at `pz` of the index words `FinEnum.equiv z` of a list `zs` of members of `blowup B d`, all below the frontier
`f`, `|zs|` in `nz`, `d` in `dd`, entries of `B` and of the vectors of `U` of at most `K` bits, the radix in `beta`,
`w / 2` in `half`, and the largest address `f + alloc m n d |zs| |U| K` fitting a word, the program writes the list
`zs.flatMap (fun z => U.map (fun u => blowup B d z *ᵥ u))` (`FVecListAt`) and leaves its address in `res`, within
`time m n d |zs| |U| K` instructions; all new cells lie in `[f, f + alloc m n d |zs| |U| K)`. Memory below `f`, the
radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 147) {K f : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {zs : List (Fin p × Fin d × Fin d)} {U : List (Fin n × Fin d → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hB : RatFamAt w x.mem (x.regs pb) B f) (hU : FVecListAt w x.mem (x.regs pu) U f)
    (hnz : x.regs nz = zs.length)
    (hzs : ∀ (t : ℕ) (ht : t < zs.length), x.mem (x.regs pz + t) = FinEnum.equiv zs[t])
    (hzf : x.regs pz + zs.length ≤ f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hUb : ∀ u ∈ U, ∀ j, ratBits (u j) ≤ K)
    (hfit : Fits w (f + alloc m n d zs.length U.length K)) :
    ∃ y, ExecWithin w program x y (time m n d zs.length U.length K) ∧
      FVecListAt w y.mem (y.regs res) (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m n d zs.length U.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pb = x.regs pb ∧
      y.regs dd = d ∧ y.regs pu = x.regs pu ∧ y.regs pz = x.regs pz ∧ y.regs nz = zs.length := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PU, hPU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPB] at hB ⊢
  rw [hPU] at hU ⊢
  rw [hPZ] at hzs hzf ⊢
  have hal : alloc m n d zs.length U.length K = zs.length * U.length * (BlowupMulVecW.alloc m n d K K + 2) +
      (zs.length * U.length + 2) + m * d + zs.length * U.length + 1 := rfl
  rw [hal] at hfit ⊢
  have hnl : x.mem PU = U.length := hU.length_eq
  have hm : x.mem (PB + 1) = m := hB.2.2.1
  have hPBf : PB + 2 + p < f := hB.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (zs.length * U.length) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (m * d) := hfit.of_le (by omega)
  have hS : (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u).length = zs.length * U.length :=
    flatMap_map_length _ _ _
  unfold program
  wram_exec [hPU, hnl, hnz, hPB, hm, hdd]
  refine WP.name fun y₀ hy₀ => ?_
  have e_mem : y₀.mem = x.mem := by subst hy₀; rfl
  have e_ee : y₀.regs ee = 0 := by subst hy₀; wram_simp
  have e_r : ∀ q : Fin 147, q ≠ one → q ≠ two → q ≠ nl → q ≠ ntot → q ≠ t → q ≠ md → q ≠ hd → q ≠ ee →
      y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst hy₀; wram_simp
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e_two : y₀.regs two = 2 := by subst hy₀; wram_simp
  have e_nl : y₀.regs nl = U.length := by subst hy₀; wram_simp [hPU, hnl]
  have e_ntot : y₀.regs ntot = zs.length * U.length := by subst hy₀; wram_simp [hPU, hnl, hnz]
  have e_md : y₀.regs md = m * d := by subst hy₀; wram_simp [hPB, hm, hdd]
  have e_hd : y₀.regs hd = 0 := by subst hy₀; wram_simp
  have e_pb : y₀.regs pb = PB := by
    rw [e_r pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPB]
  have e_pu : y₀.regs pu = PU := by
    rw [e_r pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPU]
  have e_pz : y₀.regs pz = PZ := by
    rw [e_r pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPZ]
  have e_dd : y₀.regs dd = d := by
    rw [e_r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  have e_beta : y₀.regs beta = radix w := by
    rw [e_r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hbeta]
  have e_half : y₀.regs half = w / 2 := by
    rw [e_r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hhalf]
  have e_fr : y₀.regs frontier = f := by
    rw [e_r frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hf]
  have hI₀ : Inv w y₀ (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) f
      (BlowupMulVecW.alloc m n d K K + 2) (y₀.regs ee) y₀ := by
    rw [e_ee]
    exact ⟨fun _ _ _ _ _ _ _ _ => rfl, by rw [e_fr], by rw [e_fr]; omega, by
      rw [List.take_zero, List.reverse_nil]; exact ChainOf.nil, fun _ _ => rfl⟩
  obtain ⟨y₁, hrun₁, ⟨hregs₁, hF0₁, hF1₁, hch₁, hmem₁⟩, -⟩ := ExecWithin.loop_count (index := ee) (limit := ntot)
    (N := zs.length * U.length) (T := BlowupMulVecW.time m n d K K + 22) (body := body)
    (Inv w y₀ (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) f (BlowupMulVecW.alloc m n d K K + 2))
    (fun z hz => by rw [hz.1 ntot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_ntot])
    (body_exec hw y₀ e_pb e_dd e_pu e_pz e_nl e_one e_two e_beta e_half (by rw [e_mem]; exact hB)
      (by rw [e_mem]; exact hU) (by rw [e_mem]; exact hzs) hzf hBb hUb (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [e_ee, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hF0₁ hF1₁ hch₁
  rw [List.take_of_length_le (le_of_eq hS)] at hch₁
  have g₁ : ∀ q : Fin 147, 128 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ ee → q ≠ t → q ≠ s → q ≠ rec →
      y₁.regs q = y₀.regs q := hregs₁
  have f_ntot : y₁.regs ntot = zs.length * U.length := by
    rw [g₁ ntot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_ntot]
  have f_md : y₁.regs md = m * d := by
    rw [g₁ md (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_md]
  have hcard : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  -- the list of the chain
  wram_exec [f_ntot, f_md, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ChainListW.exec hw (x₂.comap (natBank (k := 12) (n := 147) (by norm_num)))
    (L := zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) (f := F₁)
    (by show x₂.regs cFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs cNn = _; rw [hS]; subst hx₂; wram_simp [f_ntot])
    (by show x₂.regs cKk = FinEnum.card (Fin m × Fin d); rw [hcard]; subst hx₂; wram_simp [f_md])
    (by show ChainOf (FVecP w) x₂.mem (x₂.regs cHd) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hch₁)
    (by rw [hS]; exact hfit.of_le (by unfold ChainListW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hlist₂, -, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 147, 12 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ r, y₂.regs cRes = r := ⟨_, rfl⟩
  have hlist₂' : FVecListAt w y₂.mem R₂ (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u) F₂ := by
    rw [← hR₂, ← hF₂]; exact hlist₂
  have hfr₂' : F₂ = F₁ + (zs.length * U.length + 2) := by rw [← hF₂, ← hS]; exact hfr₂
  have g₂ : ∀ q : Fin 147, 128 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ ee → q ≠ t → q ≠ s → q ≠ rec →
      y₂.regs q = y₀.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [k₂ q (by omega)]
    have m₁ : q ≠ cHd := RatVec.fin_ne_of_lt h₁ (by decide)
    have m₂ : q ≠ cNn := RatVec.fin_ne_of_lt h₁ (by decide)
    have m₃ : q ≠ cKk := RatVec.fin_ne_of_lt h₁ (by decide)
    have m₄ : q ≠ cFrontier := RatVec.fin_ne_of_lt h₁ (by decide)
    subst hx₂; wram_simp
    rw [g₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  have eT₁ : zs.length * U.length * (BlowupMulVecW.time m n d K K + 22 + 2) =
      zs.length * U.length * (BlowupMulVecW.time m n d K K + 24) := rfl
  wram_exec [hR₂, hF₂]
  refine ⟨by unfold time ChainListW.time; rw [hS, eT₁]; omega, by wram_simp; exact hlist₂', by wram_simp; omega,
    by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₂ a (by omega), em₂, hmem₁ a ha, e_mem], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [g₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_beta]
  · wram_simp
    rw [g₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_half]
  · wram_simp
    rw [g₂ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pb]
  · wram_simp
    rw [g₂ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_dd]
  · wram_simp
    rw [g₂ pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pu]
  · wram_simp
    rw [g₂ pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pz]
  · wram_simp
    rw [g₂ nz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r nz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnz]

/-- **The products by members of a blow-up family on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 147 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {K f : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {zs : List (Fin p × Fin d × Fin d)} {U : List (Fin n × Fin d → ℚ)}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hB : RatFamAt w x.mem (x.regs (g pb)) B f)
    (hU : FVecListAt w x.mem (x.regs (g pu)) U f) (hnz : x.regs (g nz) = zs.length)
    (hzs : ∀ (t : ℕ) (ht : t < zs.length), x.mem (x.regs (g pz) + t) = FinEnum.equiv zs[t])
    (hzf : x.regs (g pz) + zs.length ≤ f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hUb : ∀ u ∈ U, ∀ j, ratBits (u j) ≤ K)
    (hfit : Fits w (f + alloc m n d zs.length U.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n d zs.length U.length K) ∧
      FVecListAt w y.mem (y.regs (g res)) (zs.flatMap fun z => U.map fun u => blowup B d z *ᵥ u)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n d zs.length U.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧ y.regs (g pu) = x.regs (g pu) ∧
      y.regs (g pz) = x.regs (g pz) ∧ y.regs (g nz) = zs.length ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hB hU hnz hzs hzf hBb hUb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end MapMulW

end ShortestVectorLIP.WordRAM.IqsW
