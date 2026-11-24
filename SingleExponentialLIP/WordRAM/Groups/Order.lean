import SingleExponentialLIP.WordRAM.Groups.Orbit
import SingleExponentialLIP.WordRAM.Groups.SocleFactors
import SingleExponentialLIP.WordRAM.Bignum.Mul
import SingleExponentialLIP.WordRAM.Bignum.Shift
import SingleExponentialLIP.WordRAM.Bignum.DivMod
import SingleExponentialLIP.WordRAM.Bignum.Compare
import SingleExponentialLIP.Algorithm.AltFactors

/-!
# Orders of permutation groups and the alternating-factor test on the word RAM

Section 4 of the paper computes orders of permutation groups given by generators ([KL90,
Secs. 3–4, 9]), and the proof of Lemma 10 recognizes the alternating factors among the simple
factors of the socle by a test on the degree and the order: `t ≥ 7` and `|S_i| = t!/2`, where `t` is
the degree of the minimal faithful permutation representation returned by [LST26, Thm. 2.11]. The
Level-F functions are `PermGroup.order` (`Algorithm/PermGroups.lean`, `order_eq_card`) and
`AltFactors.isAltTest` (`Algorithm/AltFactors.lean`). This file is their word-RAM (Level W)
counterpart: programs that compute them exactly. `OrderW` follows the Level-F recursion step by
step (the same generator lists in the same order; `PruneW` calls the oracle on the same arguments
as `pruneBy`). No change of the Level-F definitions was needed. The file proves no numbered lemma
of the paper.

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written first.
Each program has a main theorem `exec` and a form `exec_rename` on injectively renamed registers.
No reserved cell is written after the call of a cited code (the hazard noted in
`docs/BIGNUM_BRIEF.md`): every array is allocated at the frontier after the calls that precede it,
the membership code is called only inside `PruneW`, which uses only its flag, and the output of
[LST26] is used only through its degree cell, read immediately after the call.

## Level F

* `orderFrom O ps βs`: `orderAux` on generator lists. The generators of the chain evolve as
  `prune O S` (`perms_pstabInit_eq_prune`), then `prune O ((schreier ps β).map Prod.fst)`
  (`perms_pstabStep_eq_prune`); `orderAux_eq_orderFrom`, `order_eq_orderFrom`. Every list has at
  most `N²` entries (`length_prune_le_sq`, from `length_prune_le` and `log_card_le`), orbits at most
  `N` points, so there are at most `N³` Schreier generators per level. `orbit_length_eq_div`: the
  orbit length is the number of Schreier generators divided by the number of generators (`1` for
  none). Partial products and the order have at most `N² + 1` digits
  (`digitLen_le_of_mul_orderFrom`, `log_permOrder_le`).
* `isAltTest_toNat`: the test is `if t < 7 then 0 else if order X / order gR = t!/2 then 1 else 0`;
  `digitLen_factorial_le` (`j!` has at most `t² + 1` digits for `j ≤ t`), `permOrder_pos`.

## Programs

* `PermProgToListW` (12 registers `pa 0, frontier 1, res 2, …`): from a list of permutations with
  programs (`PermProgListAt`, the output of `SchreierW`), the list of its permutations
  (`PermListAt` at `f`, pointers shared with the input); `time n = 8 n + 10`, frontier
  `f + 1 + n`.
* `OrderW` (`96 + (C.r + 16)` registers: own registers `pS 0, nn 1, beta 2, half 3, frontier 4,
  res 5, …`, the bank `20–95` shared by `SchreierW`, `PermProgToListW`, `NatOfWord` and `NatMul`,
  and `PruneW` with the membership code `C` at `96, …`): prune the input generators (`PruneW`),
  start the product at `1` (`NatOfWord`), and for each base point `β = 0, …, N - 1` compute the
  Schreier generators of the stabilizer (`SchreierW`), the orbit length (one word division), the
  list of their permutations (`PermProgToListW`), the pruned list as the next generators
  (`PruneW`), and the product times the orbit length (`NatOfWord`, `NatMul`). The order is a block
  at the address in `res`, inside `[f, frontier)`. With `iterTime`, `iterAlloc` the bounds of one
  level at the worst sizes (`N²` generators, `N³` Schreier generators, `N² + 1` digits),
  `time C N s = PruneW.time C N s + NatOfWord.time 1 + N (iterTime C N + 2) + 30` and
  `alloc C N s = PruneW.alloc C N s + NatOfWord.alloc 1 + N · iterAlloc C N`; in closed form
  (`time_le`, `alloc_le`), with `B = (C.c (N + s + N³ + 1))^C.c` the membership bound at the largest
  call, `time ≤ (s + N⁴ + 1) (B + 1000 (N + 1)⁵)` and `alloc ≤ (s + N + 1) (B + 100 (N + 1)⁵)`.
* `IsAltTestW` (`48 + ((96 + C.r + 16) + CQ.r)` registers: own registers `pX 0, pR 1, nn 2,
  beta 3, half 4, frontier 5, flag 6, …`, the bank `20–46` of `NatDivMod`, `NatShr1`, `NatCmp`,
  `NatOfWord`, `NatMul`, and the bank `48, …` shared by `OrderW` and the [LST26] code `CQ`): the
  degree `t` (`SimpleQuotientRepCode`), `order X` and `order gR` (`OrderW`), their quotient
  (`NatDivMod`), `t!` (a loop of `NatOfWord` and `NatMul`), `t!/2` (`NatShr1`), the comparison
  (`NatCmp`) and the flag. The bounds use `T = (CQ.c (N + |X| + |gR| + 1))^CQ.c`, which bounds `t`
  (`run_size`); in closed form, with `B` the membership bound at `N + |X| + |gR| + N³`,
  `time ≤ 2 (|X| + |gR| + N⁴ + 1) (B + 1000 (N + 1)⁵) + 400 (N + 1)⁴ + 300 (T + 1)³` and
  `alloc ≤ 2 (|X| + |gR| + N + 1) (B + 100 (N + 1)⁵) + 20 (N + 1)⁴ + 20 (T + 1)³`.

## Main results

* `PermProgToListW.exec`: the written list is `L.map Prod.fst`.
* `OrderW.exec`: the written block is `PermGroup.order O S` (`= |⟨S⟩|`).
* `IsAltTestW.exec`: `flag = (AltFactors.isAltTest OM OQ X gR).toNat`.
* `OrderW.time_le`, `OrderW.alloc_le`, `IsAltTestW.time_le`, `IsAltTestW.alloc_le`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

section OrderLevelF

open Algorithm Algorithm.PermGroup

variable {N : ℕ}

/-- Pruning a list of pairs by their first components, then forgetting the second components,
is pruning the first components. -/
theorem prune_map_fst {α : Type*} (O : MembershipOracle) (L : List (Equiv.Perm (Fin N) × α)) :
    prune O (L.map Prod.fst) = (pruneBy O Prod.fst L).map Prod.fst := by
  unfold prune
  rw [pruneBy_map]
  rfl

/-- The generators after a level of the chain are the pruned Schreier generators. -/
theorem perms_pstabStep_eq_prune (O : MembershipOracle) (st : ChainState N) (β : Fin N) :
    (pstabStep O st β).perms = prune O ((schreier st.perms β).map Prod.fst) := by
  rw [perms_pstabStep, prune_map_fst]

/-- The initial generators of the chain are the pruned input generators. -/
theorem perms_pstabInit_eq_prune (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    (pstabInit O S).perms = prune O S := by
  rw [perms_pstabInit, ← prune_map_fst, List.map_map]
  have : (Prod.fst ∘ fun i => (S.getD i 1, i)) = fun i => S.getD i 1 := rfl
  rw [this, map_range_getD]

/-- **The order recursion on generator lists.** The product of the orbit lengths along the
chain through `βs`, where from the generators `ps` the next generators are the pruned
permutations of the Schreier generators of the stabilizer of `β`. -/
def orderFrom (O : MembershipOracle) : List (Equiv.Perm (Fin N)) → List (Fin N) → ℕ
  | _, [] => 1
  | ps, β :: βs => (orbitTransversal ps β).length *
      orderFrom O (prune O ((schreier ps β).map Prod.fst)) βs

/-- `orderAux` depends only on the generators of the state, through `orderFrom`. -/
theorem orderAux_eq_orderFrom (O : MembershipOracle) :
    ∀ (βs : List (Fin N)) (st : ChainState N), orderAux O st βs = orderFrom O st.perms βs
  | [], _ => rfl
  | β :: βs, st => by
    rw [orderAux, orderFrom, orderAux_eq_orderFrom O βs, perms_pstabStep_eq_prune]

/-- **`order` on generator lists**: the generators evolve as `prune O S`, then
`prune O ((schreier ps β).map Prod.fst)` at each point `β = 0, …, N - 1`. -/
theorem order_eq_orderFrom (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    order O S = orderFrom O (prune O S) (List.finRange N) := by
  rw [order, orderAux_eq_orderFrom, perms_pstabInit_eq_prune]

/-- With no generators, a round of the orbit search finds nothing. -/
theorem orbitRound_nil_gens (L : List (Fin N × SLP)) : orbitRound [] L = L := by
  have h : orbitTasks [] L = [] := by
    simp only [orbitTasks, List.length_nil, List.range_zero, List.map_nil]
    exact List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  rw [orbitRound, h, List.foldl_nil]

/-- With no generators, the orbit search returns its start. -/
theorem orbitIter_nil_gens : ∀ (k : ℕ) (L : List (Fin N × SLP)), orbitIter [] k L = L
  | 0, _ => rfl
  | k + 1, L => by simp [orbitIter, orbitRound_nil_gens]

/-- The orbit of `β` under the trivial group is `[(β, [])]`. -/
theorem orbitTransversal_nil_gens (β : Fin N) : orbitTransversal [] β = [(β, [])] :=
  orbitIter_nil_gens N _

/-- **The orbit length from the Schreier generators.** There are `|orbit| · |S|` Schreier
generators, so the orbit length is their number divided by `|S|`, and `1` for `S = []`. -/
theorem orbit_length_eq_div (S : List (Equiv.Perm (Fin N))) (β : Fin N) :
    (if S.length = 0 then 1 else (schreier S β).length / S.length) =
      (orbitTransversal S β).length := by
  split_ifs with h
  · rw [List.length_eq_zero_iff.1 h, orbitTransversal_nil_gens]
    rfl
  · rw [length_schreier, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)]

/-- An orbit list is nonempty. -/
theorem orbitTransversal_length_pos (S : List (Equiv.Perm (Fin N))) (β : Fin N) :
    0 < (orbitTransversal S β).length := by
  obtain ⟨l, hl⟩ := orbitTransversal_eq_cons S β
  rw [hl]
  exact Nat.succ_pos _

/-- `orderFrom` is positive. -/
theorem orderFrom_pos (O : MembershipOracle) :
    ∀ (ps : List (Equiv.Perm (Fin N))) (βs : List (Fin N)), 0 < orderFrom O ps βs
  | _, [] => Nat.one_pos
  | ps, β :: βs => Nat.mul_pos (orbitTransversal_length_pos ps β) (orderFrom_pos O _ βs)

/-- One step of `orderFrom` along the points `k, k + 1, …, N - 1`. -/
theorem orderFrom_drop (O : MembershipOracle) (ps : List (Equiv.Perm (Fin N))) {k : ℕ}
    (hk : k < N) :
    orderFrom O ps ((List.finRange N).drop k) =
      (orbitTransversal ps ⟨k, hk⟩).length *
        orderFrom O (prune O ((schreier ps ⟨k, hk⟩).map Prod.fst))
          ((List.finRange N).drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons (by simpa using hk)]
  simp [orderFrom]

/-- After all points, `orderFrom` is `1`. -/
theorem orderFrom_drop_self (O : MembershipOracle) (ps : List (Equiv.Perm (Fin N))) :
    orderFrom O ps ((List.finRange N).drop N) = 1 := by
  rw [List.drop_of_length_le (by simp)]
  rfl

/-- A pruned list of permutations of degree `N` has at most `N²` entries. -/
theorem length_prune_le_sq (O : MembershipOracle) (L : List (Equiv.Perm (Fin N))) :
    (prune O L).length ≤ N * N :=
  (length_prune_le O L).trans (log_card_le _)

/-- The order has at most `N²` bits beyond the first. -/
theorem log_permOrder_le (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    Nat.log 2 (order O S) ≤ N * N := by
  rw [order_eq_card]
  exact log_card_le _

/-- A partial product of the orbit lengths has at most `N² + 1` digits. -/
theorem digitLen_le_of_mul_orderFrom {w : ℕ} (hw : 2 ≤ w) (O : MembershipOracle)
    {S ps : List (Equiv.Perm (Fin N))} {βs : List (Fin N)} {a : ℕ}
    (h : a * orderFrom O ps βs = order O S) : digitLen w a ≤ N * N + 1 := by
  have hle : a ≤ order O S := by
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (orderFrom_pos O ps βs)
  have h1 := digitLen_le_log hw a
  have h2 := Nat.log_mono_right (b := 2) hle
  have h3 := log_permOrder_le O S
  omega

end OrderLevelF

/-! ### From permutations with programs to permutations -/

namespace PermProgToListW

open Algorithm

/-- Input: the address of the list of pairs (`PermProgListAt`; preserved). -/
abbrev pa : Fin 12 := 0
/-- The frontier. -/
abbrev frontier : Fin 12 := 1
/-- Output: the address of the list of permutations, the initial frontier. -/
abbrev res : Fin 12 := 2
/-- The length of the list. -/
abbrev n : Fin 12 := 3
/-- Loop index. -/
abbrev i : Fin 12 := 4
/-- The address of the first permutation pointer of the input. -/
abbrev sp : Fin 12 := 5
/-- The address of the first pointer of the output. -/
abbrev dst : Fin 12 := 6
/-- Scratch. -/
abbrev t : Fin 12 := 7
/-- Scratch address. -/
abbrev addr : Fin 12 := 8
/-- Constant one. -/
abbrev one : Fin 12 := 9

/-- Copy the permutation pointer of the entry `i` (at `sp + 2 i`) to `dst + i`. -/
def body : Code .standard 12 := ram[
  addr ← sp + i; addr ← addr + i; t ← *addr; addr ← dst + i; *addr ← t; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- Write the length at the frontier, then the permutation pointers of the entries, and advance
the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; n ← *pa; *res ← n; sp ← pa + one; dst ← res + one;
  i ← #0; ⟪loop⟫; frontier ← dst + n ]

/-- The instruction bound for `n` entries. -/
def time (n : ℕ) : ℕ := 8 * n + 10

/-- The loop invariant after `j` entries. -/
private def Inv (q f len : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs sp = q + 1 ∧ y.regs dst = f + 1 ∧ y.regs n = len ∧ y.regs one = 1 ∧
    (∀ k < j, y.mem (f + 1 + k) = m (q + 1 + 2 * k)) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m f len a

/-- One entry: the permutation pointer of entry `j` is copied. -/
private theorem body_step {w q f len : ℕ} {m : ℕ → ℕ} (hq : q + 1 + 2 * len ≤ f)
    (hfit : Fits w (f + 1 + len)) (y : Data 12) (hy : Inv q f len m (y.regs i) y)
    (hlt : y.regs i < len) :
    ∃ z, ExecWithin w body y z 6 ∧ Inv q f len m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hys, hyd, hyn, hyo, hdone, hrest⟩ := hy
  have hread : y.mem (q + 1 + j + j) = m (q + 1 + 2 * j) := by
    rw [hrest _ (by omega), Function.update_of_ne (by omega)]
    congr 1
    omega
  have h1 : Fits w (q + 1 + j) := hfit.of_le (by omega)
  have h2 : Fits w (q + 1 + j + j) := hfit.of_le (by omega)
  have h3 : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have h4 : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => m (q + 1 + 2 * k)) hdone hrest rfl
  unfold body
  wram_exec [hys, hj, hyd, hyo, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hys], by wram_simp [hyd], by wram_simp [hyn], by wram_simp [hyo], hc', hr'⟩

/-- **Permutations of a list of pairs** (`L.map Prod.fst`). With a list `L` of permutations with
programs at `pa` (`PermProgListAt`) below the frontier `f` and `f + 1 + |L|` fitting a word, the
program writes the list `L.map Prod.fst` at `f` (`PermListAt`; its pointers are those of the
input) within `8 |L| + 10` instructions; the frontier ends at `f + 1 + |L|`, and memory below `f`
and the register `pa` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {L : List (Equiv.Perm (Fin N) × SLP)}
    (hf : x.regs frontier = f) (hL : PermProgListAt w x.mem (x.regs pa) L f)
    (hfit : Fits w (f + 1 + L.length)) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (L.map Prod.fst) (y.regs frontier) ∧
      y.regs frontier = f + 1 + L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa := by
  obtain ⟨hq, hlen, hcells⟩ := hL
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfq : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hff : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hlen]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pa) f L.length x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    unfold Inv
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨-, hzd, hzn, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body)
      (Inv (x.regs pa) f L.length x.mem) (fun y hy => hy.2.2.1)
      (body_step hq hfit) (by omega) hP
  have hzr : z.regs res = y.regs res := hz.regs_eq (by decide)
  have hza : z.regs pa = y.regs pa := hz.regs_eq (by decide)
  rw [hyi] at hz
  subst hy
  refine WP.of_execWithin hz ?_
  wram_exec [hzd, hzn]
  have hlow : ∀ a < f, z.mem a = x.mem a := fun a ha => by
    rw [hrest a (by omega), Function.update_of_ne (by omega)]
  refine ⟨by wram_simp [hzr], ⟨?_, ?_, fun k hk => ?_⟩, by wram_simp,
    fun a ha => by wram_simp; exact hlow a ha, by wram_simp [hza]⟩
  · wram_simp
    rw [List.length_map]
  · wram_simp
    rw [hrest f (by omega), Function.update_self, List.length_map]
  · rw [List.length_map] at hk
    wram_simp
    rw [hdone k hk, List.getElem_map]
    exact (((hcells k hk).1.mono_mem hlow).mono (by omega))

/-- `PermProgToListW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {N f : ℕ}
    {L : List (Equiv.Perm (Fin N) × SLP)} (hf : x.regs (g frontier) = f)
    (hL : PermProgListAt w x.mem (x.regs (g pa)) L f) (hfit : Fits w (f + 1 + L.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (L.map Prod.fst) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PermProgToListW

/-! ### The order of a permutation group -/

namespace OrderW

open Algorithm Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the register bank of `PruneW`. -/
def bk (C : MembershipCode O) : ℕ := C.r + 16

/-- Input: the address of the generators `S` (`PermListAt`; preserved). -/
abbrev pS {M : ℕ} : Fin (96 + M) := ⟨0, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn {M : ℕ} : Fin (96 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (96 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (96 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (96 + M) := ⟨4, by omega⟩
/-- Output: the address of the order (a block, `Holds`). -/
abbrev res {M : ℕ} : Fin (96 + M) := ⟨5, by omega⟩
/-- The address of the current generators (`PermListAt`). -/
abbrev pP {M : ℕ} : Fin (96 + M) := ⟨6, by omega⟩
/-- The address of the product of the orbit lengths so far (a block). -/
abbrev pA {M : ℕ} : Fin (96 + M) := ⟨7, by omega⟩
/-- The current base point `β` (loop index). -/
abbrev kk {M : ℕ} : Fin (96 + M) := ⟨8, by omega⟩
/-- The length of the orbit of `β`. -/
abbrev olen {M : ℕ} : Fin (96 + M) := ⟨9, by omega⟩
/-- The address of the Schreier generators (`PermProgListAt`). -/
abbrev pQ {M : ℕ} : Fin (96 + M) := ⟨10, by omega⟩
/-- The address of their permutations (`PermListAt`). -/
abbrev pC {M : ℕ} : Fin (96 + M) := ⟨11, by omega⟩
/-- The number of Schreier generators. -/
abbrev lq {M : ℕ} : Fin (96 + M) := ⟨12, by omega⟩
/-- The number of current generators. -/
abbrev ls {M : ℕ} : Fin (96 + M) := ⟨13, by omega⟩
/-- Scratch. -/
abbrev tmp {M : ℕ} : Fin (96 + M) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (96 + M) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (96 + M) := ⟨16, by omega⟩

/-- The bank shared by `SchreierW` (76 registers), `PermProgToListW`, `NatOfWord` and `NatMul`:
register `j` of the routine is register `20 + j`. -/
def fbank {M k : ℕ} (hk : k ≤ 76) (j : Fin k) : Fin (96 + M) :=
  ⟨20 + j.val, by have := j.2; omega⟩

/-- The bank of `PruneW` (`C.r + 16` registers): register `j` is register `96 + j`. -/
def pbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (96 + bk C) :=
  ⟨96 + j.val, by have := j.2; unfold bk; omega⟩

/-- `SchreierW` in the shared bank. -/
abbrev sbank {M : ℕ} : Fin 76 → Fin (96 + M) := fbank le_rfl
/-- `PermProgToListW` in the shared bank. -/
abbrev cbank {M : ℕ} : Fin 12 → Fin (96 + M) := fbank (by norm_num)
/-- `NatOfWord` in the shared bank. -/
abbrev wbank {M : ℕ} : Fin 10 → Fin (96 + M) := fbank (by norm_num)
/-- `NatMul` in the shared bank. -/
abbrev mbank {M : ℕ} : Fin 25 → Fin (96 + M) := fbank (by norm_num)

/-- Bank register `SchreierW.pg`. -/
abbrev sPg {M : ℕ} : Fin (96 + M) := sbank SchreierW.pg
/-- Bank register `SchreierW.nn`. -/
abbrev sNn {M : ℕ} : Fin (96 + M) := sbank SchreierW.nn
/-- Bank register `SchreierW.bp`. -/
abbrev sBp {M : ℕ} : Fin (96 + M) := sbank SchreierW.bp
/-- Bank register `SchreierW.frontier`. -/
abbrev sFr {M : ℕ} : Fin (96 + M) := sbank SchreierW.frontier
/-- Bank register `SchreierW.res`. -/
abbrev sRes {M : ℕ} : Fin (96 + M) := sbank SchreierW.res
/-- Bank register `PermProgToListW.pa`. -/
abbrev cPa {M : ℕ} : Fin (96 + M) := cbank PermProgToListW.pa
/-- Bank register `PermProgToListW.frontier`. -/
abbrev cFr {M : ℕ} : Fin (96 + M) := cbank PermProgToListW.frontier
/-- Bank register `PermProgToListW.res`. -/
abbrev cRes {M : ℕ} : Fin (96 + M) := cbank PermProgToListW.res
/-- Bank register `NatOfWord.vv`. -/
abbrev wVv {M : ℕ} : Fin (96 + M) := wbank NatOfWord.vv
/-- Bank register `NatOfWord.beta`. -/
abbrev wBeta {M : ℕ} : Fin (96 + M) := wbank NatOfWord.beta
/-- Bank register `NatOfWord.frontier`. -/
abbrev wFr {M : ℕ} : Fin (96 + M) := wbank NatOfWord.frontier
/-- Bank register `NatOfWord.res`. -/
abbrev wRes {M : ℕ} : Fin (96 + M) := wbank NatOfWord.res
/-- Bank register `NatMul.pa`. -/
abbrev mPa {M : ℕ} : Fin (96 + M) := mbank NatMul.pa
/-- Bank register `NatMul.pb`. -/
abbrev mPb {M : ℕ} : Fin (96 + M) := mbank NatMul.pb
/-- Bank register `NatMul.beta`. -/
abbrev mBeta {M : ℕ} : Fin (96 + M) := mbank NatMul.beta
/-- Bank register `NatMul.frontier`. -/
abbrev mFr {M : ℕ} : Fin (96 + M) := mbank NatMul.frontier
/-- Bank register `NatMul.res`. -/
abbrev mRes {M : ℕ} : Fin (96 + M) := mbank NatMul.res

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (96 + bk C) := pbank C (PruneW.pl (C := C))
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (96 + bk C) := pbank C (PruneW.beta (C := C))
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (96 + bk C) := pbank C (PruneW.half (C := C))
/-- Bank register `PruneW.frontier`. -/
abbrev qFr : Fin (96 + bk C) := pbank C (PruneW.frontier (C := C))
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (96 + bk C) := pbank C (PruneW.res (C := C))

end Roles

/-- `SchreierW` in its bank. -/
def schCode {M : ℕ} : Code .standard (96 + M) := SchreierW.program.rename sbank
/-- `PermProgToListW` in its bank. -/
def convCode {M : ℕ} : Code .standard (96 + M) := PermProgToListW.program.rename cbank
/-- `NatOfWord` in its bank. -/
def wordCode {M : ℕ} : Code .standard (96 + M) := NatOfWord.program.rename wbank
/-- `NatMul` in its bank. -/
def mulCode {M : ℕ} : Code .standard (96 + M) := NatMul.program.rename mbank
/-- `PruneW` (with the membership oracle `C`) in its bank. -/
def pruneCode (C : MembershipCode O) : Code .standard (96 + bk C) :=
  (PruneW.program C).rename (pbank C)

/-- The orbit length: `1` if there are no generators, and the number of Schreier generators
divided by the number of generators otherwise. -/
def orbLen {M : ℕ} : Code .standard (96 + M) :=
  ram[ if ls = zero then [ olen ← one ] else [ olen ← lq / ls ] ]

/-- The first part of an iteration: the Schreier generators of the stabilizer of `β = kk` in the
group generated by the current generators (`SchreierW`), the orbit length, and the list of the
permutations of the Schreier generators (`PermProgToListW`). -/
def front {M : ℕ} : Code .standard (96 + M) := ram[
  sPg ← pP; sNn ← nn; sBp ← kk; sFr ← frontier; ⟪schCode⟫; pQ ← sRes; frontier ← sFr;
  lq ← *pQ; ls ← *pP; ⟪orbLen⟫;
  cPa ← pQ; cFr ← frontier; ⟪convCode⟫; pC ← cRes; frontier ← cFr ]

/-- The second part: prune the permutations of the Schreier generators (`PruneW`); the kept
permutations are the next generators. -/
def middle (C : MembershipCode O) : Code .standard (96 + bk C) := ram[
  qPl ← pC; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪pruneCode C⟫; pP ← qRes;
  frontier ← qFr ]

/-- The third part: multiply the product by the orbit length (`NatOfWord`, `NatMul`) and move to
the next point. -/
def back {M : ℕ} : Code .standard (96 + M) := ram[
  wVv ← olen; wBeta ← beta; wFr ← frontier; ⟪wordCode⟫; tmp ← wRes; frontier ← wFr;
  mPa ← pA; mPb ← tmp; mBeta ← beta; mFr ← frontier; ⟪mulCode⟫; pA ← mRes; frontier ← mFr;
  kk ← kk + one ]

/-- One iteration, for the base point `β = kk`. -/
def body (C : MembershipCode O) : Code .standard (96 + bk C) := ram[
  ⟪front⟫; ⟪middle C⟫; ⟪back⟫ ]

/-- The iterations over the base points `β = 0, …, N - 1`. -/
def loop (C : MembershipCode O) : Code .standard (96 + bk C) := .loop (.lt kk nn) (body C)

/-- The start: the pruned input generators (`PruneW`) and the product `1` (`NatOfWord`). -/
def init (C : MembershipCode O) : Code .standard (96 + bk C) := ram[
  one ← #1; zero ← #0;
  qPl ← pS; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪pruneCode C⟫; pP ← qRes;
  frontier ← qFr;
  wVv ← one; wBeta ← beta; wFr ← frontier; ⟪wordCode⟫; pA ← wRes; frontier ← wFr; kk ← #0 ]

/-- **The order** (refines `PermGroup.order`): prune the input generators, then for each base
point `β = 0, …, N - 1` multiply the product by the orbit length and replace the generators by
the pruned permutations of the Schreier generators of the stabilizer of `β`. -/
def program (C : MembershipCode O) : Code .standard (96 + bk C) := ram[
  ⟪init C⟫; ⟪loop C⟫; res ← pA ]

/-! #### Costs -/

/-- The instruction bound of one iteration, for degree `N`: at most `N²` current generators
(`length_prune_le_sq`), at most `N³` Schreier generators, and a product of at most `N² + 1`
digits (`digitLen_le_of_mul_orderFrom`). -/
def iterTime (C : MembershipCode O) (N : ℕ) : ℕ :=
  SchreierW.time N (N * N) + PermProgToListW.time (N * (N * N)) + PruneW.time C N (N * (N * N)) +
    NatOfWord.time 3 + NatMul.time (N * N + 1) 3 + 50

/-- The cells allocated by one iteration, for degree `N` (including the scratch of the oracle
calls, which every call reuses). -/
def iterAlloc (C : MembershipCode O) (N : ℕ) : ℕ :=
  SchreierW.alloc N (N * N) + (1 + N * (N * N)) + PruneW.alloc C N (N * (N * N)) +
    NatOfWord.alloc 3 + NatMul.alloc (N * N + 1) 3

/-- **The instruction bound** for degree `N` and `s` input generators: the initial pruning, the
product `1`, and `N` iterations. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  PruneW.time C N s + NatOfWord.time 1 + N * (iterTime C N + 2) + 30

/-- **The cells allocated** for degree `N` and `s` input generators. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  PruneW.alloc C N s + NatOfWord.alloc 1 + N * iterAlloc C N

/-- `SchreierW.time` is monotone in the number of generators. -/
theorem schreier_time_mono (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    SchreierW.time N s ≤ SchreierW.time N s' := by
  rw [SchreierW.time_eq, SchreierW.time_eq]
  gcongr

/-- `SchreierW.alloc` is monotone in the number of generators. -/
theorem schreier_alloc_mono (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    SchreierW.alloc N s ≤ SchreierW.alloc N s' := by
  rw [SchreierW.alloc_eq, SchreierW.alloc_eq]
  gcongr

/-- `PruneW.time` is monotone in the number of entries. -/
theorem prune_time_mono (C : MembershipCode O) (N : ℕ) {m m' : ℕ} (h : m ≤ m') :
    PruneW.time C N m ≤ PruneW.time C N m' := by
  unfold PruneW.time PruneW.bodyTime
  have h1 := membership_citedPolyBound_le C.c (show N + m ≤ N + m' by omega)
  gcongr

/-- `PruneW.alloc` is monotone in the number of entries. -/
theorem prune_alloc_mono (C : MembershipCode O) (N : ℕ) {m m' : ℕ} (h : m ≤ m') :
    PruneW.alloc C N m ≤ PruneW.alloc C N m' := by
  unfold PruneW.alloc
  have h1 := membership_citedPolyBound_le C.c (show N + m ≤ N + m' by omega)
  gcongr

/-- `NatMul.time` is monotone. -/
theorem mul_time_mono {la la' lb lb' : ℕ} (ha : la ≤ la') (hb : lb ≤ lb') :
    NatMul.time la lb ≤ NatMul.time la' lb' := by
  unfold NatMul.time
  gcongr

/-- The orbit length program sets `olen` to `1` if `s = 0` and to `q / s` otherwise. -/
theorem orbLen_exec {M w : ℕ} (y : Data (96 + M)) {q s : ℕ} (hq : y.regs lq = q)
    (hs : y.regs ls = s) (h0 : y.regs zero = 0) (h1 : y.regs one = 1) (hfq : Fits w q) :
    ∃ z, ExecWithin w orbLen y z 3 ∧ z = y.set olen (if s = 0 then 1 else q / s) := by
  have hfq' : Fits w (q / s) := hfq.of_le (Nat.div_le_self _ _)
  unfold orbLen
  by_cases hs0 : s = 0
  · wram_exec [hs, h0, h1, hs0]
    rw [ite_eq_left hs0]
  · wram_exec [hq, hs, h0]
    rw [ite_eq_right hs0]

/-! #### Registers -/

/-- The shared bank is not among the own registers nor in the bank of `PruneW`. -/
theorem fbank_ne {M k : ℕ} (hk : k ≤ 76) (j : Fin k) (i : Fin (96 + M))
    (hi : i.val < 20 ∨ 96 ≤ i.val) : fbank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fbank] at h₁
  omega

/-- The shared bank is injective. -/
theorem fbank_injective {M k : ℕ} (hk : k ≤ 76) : (fbank (M := M) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [fbank] at this
  exact Fin.ext (by omega)

/-- The bank of `PruneW` is not among the registers below `96`. -/
theorem pbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (96 + bk C))
    (hi : i.val < 96) : pbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [pbank] at this
  omega

/-- The bank of `PruneW` is injective. -/
theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [pbank] at this
  exact Fin.ext (by omega)

/-- The input roles of `PruneW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPl (C := C)) ≠ qBeta ∧ (qPl (C := C)) ≠ qHalf ∧ (qPl (C := C)) ≠ qFr ∧
      (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧ (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [pbank] at h

/-! #### The first part of an iteration -/

/-- **The state after the first part of an iteration** from `y` (frontier `F`, generators `ps`,
base point `β`): the own registers other than `pQ`, `frontier`, `lq`, `ls`, `olen`, `pC` are
unchanged; `olen` holds the orbit length; the permutations of the Schreier generators are at
`pC` (`PermListAt`), ending at the frontier; they lie above `F`; memory below `F` is unchanged. -/
structure FrontPost {M : ℕ} (w : ℕ) {N : ℕ} (ps : List (Equiv.Perm (Fin N))) (β : Fin N)
    (F : ℕ) (y z : Data (96 + M)) : Prop where
  keep : ∀ i : Fin (96 + M), i.val < 20 → i ≠ pQ → i ≠ frontier → i ≠ lq → i ≠ ls →
    i ≠ olen → i ≠ pC → z.regs i = y.regs i
  olen_eq : z.regs olen = (orbitTransversal ps β).length
  conv : PermListAt w z.mem (z.regs pC) ((schreier ps β).map Prod.fst) (z.regs frontier)
  fr_eq : z.regs frontier = z.regs pC + 1 + (schreier ps β).length
  lo : F ≤ z.regs pC
  hi : z.regs pC ≤ F + SchreierW.alloc N ps.length
  mem_eq : ∀ c < F, z.mem c = y.mem c

/-- **The first part of an iteration**: the Schreier generators of the stabilizer of `β`
(`SchreierW`), the orbit length (`orbit_length_eq_div`), and the permutations of the Schreier
generators (`PermProgToListW`). -/
theorem front_exec {M w : ℕ} (y : Data (96 + M)) {N F : ℕ} {ps : List (Equiv.Perm (Fin N))}
    {β : Fin N} (hF : y.regs frontier = F) (hn : y.regs nn = N) (hkk : y.regs kk = (β : ℕ))
    (h0 : y.regs zero = 0) (h1 : y.regs one = 1)
    (hps : PermListAt w y.mem (y.regs pP) ps F)
    (hfit : Fits w (F + SchreierW.alloc N ps.length + 1 + N * ps.length)) :
    ∃ z, ExecWithin w front y z
        (SchreierW.time N ps.length + PermProgToListW.time (N * ps.length) + 20) ∧
      FrontPost w ps β F y z := by
  have hsch : (schreier ps β).length = (orbitTransversal ps β).length * ps.length :=
    length_schreier ps β
  have hsN : (schreier ps β).length ≤ N * ps.length := by
    rw [hsch]
    exact Nat.mul_le_mul_right _ (length_orbitTransversal_le ps β)
  have hfS : Fits w (F + SchreierW.alloc N ps.length) := hfit.of_le (by omega)
  obtain ⟨P0, hP0⟩ : ∃ p, y.regs pP = p := ⟨_, rfl⟩
  rw [hP0] at hps
  have hPF := hps.1
  have hPlen := hps.2.1
  unfold front
  wram_exec [hP0, hn, hkk, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (SchreierW.exec (y₁.comap sbank) (N := N) (S := ps) (β := β) (f := F)
      (by show y₁.regs sFr = F; subst hy₁; wram_simp)
      (by show y₁.regs sNn = N; subst hy₁; wram_simp)
      (by show y₁.regs sBp = (β : ℕ); subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs sPg) ps F; rw [em₁]; subst hy₁; wram_simp; exact hps)
      hfS)
    renamed (fbank_injective _) with z₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  obtain ⟨Q0, hQ0⟩ : ∃ q, z₁.regs sRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', z₁.regs sFr = F' := ⟨_, rfl⟩
  have hout₁' : PermProgListAt w z₁.mem Q0 (schreier ps β) F₁ := by
    rw [← hQ0, ← hF₁]
    exact hout₁
  have hlo₁' : F ≤ Q0 := by rw [← hQ0]; exact hlo₁
  have hhi₁' : F₁ ≤ F + SchreierW.alloc N ps.length := by rw [← hF₁]; exact hhi₁
  have hQF := hout₁'.1
  have hlq : z₁.mem Q0 = (schreier ps β).length := hout₁'.2.1
  have k₁ : ∀ i : Fin (96 + M), i.val < 20 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => fbank_ne _ j i (Or.inl hi)
  have z₁P : z₁.regs pP = P0 := by rw [k₁ pP (by simp)]; subst hy₁; wram_simp [hP0]
  have z₁zero : z₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hy₁; wram_simp [h0]
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hy₁; wram_simp [h1]
  have hls : z₁.mem P0 = ps.length := by rw [hmem₁ P0 (by omega), em₁, hPlen]
  have hfq : Fits w (schreier ps β).length := hfit.of_le (by omega)
  wram_exec [hQ0, hF₁, hlq, z₁P, hls]
  refine WP.name fun y₂ hy₂ => ?_
  obtain ⟨y₃, hy₃, rfl⟩ := orbLen_exec (w := w) y₂ (q := (schreier ps β).length)
    (s := ps.length) (by subst hy₂; wram_simp) (by subst hy₂; wram_simp)
    (by subst hy₂; wram_simp [z₁zero]) (by subst hy₂; wram_simp [z₁one]) hfq
  refine WP.of_execWithin hy₃ ?_
  rw [orbit_length_eq_div]
  have hfC : Fits w (F₁ + 1 + (schreier ps β).length) := hfit.of_le (by omega)
  wram_exec
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = z₁.mem := by subst hy₄; subst hy₂; rfl
  wram_call (PermProgToListW.exec (y₄.comap cbank) (f := F₁) (L := schreier ps β)
      (by show y₄.regs cFr = F₁; subst hy₄; subst hy₂; wram_simp)
      (by
        show PermProgListAt w y₄.mem (y₄.regs cPa) (schreier ps β) F₁
        rw [em₄]; subst hy₄; subst hy₂; wram_simp; exact hout₁')
      hfC)
    renamed (fbank_injective _) with z₄ ⟨⟨hres₄, hconv₄, hfr₄, hmem₄, -⟩, hframe₄⟩
  have k₄ : ∀ i : Fin (96 + M), i.val < 20 → z₄.regs i = y₄.regs i :=
    fun i hi => hframe₄ i fun j => fbank_ne _ j i (Or.inl hi)
  have hT : PermProgToListW.time (schreier ps β).length ≤ PermProgToListW.time (N * ps.length) := by
    unfold PermProgToListW.time
    omega
  wram_exec [hres₄, hfr₄]
  refine ⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₄ i hi]
    subst hy₄
    wram_simp
    subst hy₂
    wram_simp
    rw [k₁ i hi]
    subst hy₁
    wram_simp
  · wram_simp
    rw [k₄ olen (by simp)]
    subst hy₄
    wram_simp
  · wram_simp
    rw [← hfr₄]
    exact hconv₄
  · wram_simp
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem₄ c (by omega), em₄, hmem₁ c hc, em₁]

/-! #### The second part of an iteration -/

/-- **The state after the second part of an iteration** from `z` (frontier `F₂`, the permutations
`ps'` of the Schreier generators at `pC`): the own registers other than `pP` and `frontier` are
unchanged; the pruned list `prune O ps'` is at `pP = F₂` (`PermListAt`), ending at the frontier
`F₂ + 2 + 2 |ps'|`; memory below `F₂` is unchanged. -/
structure MidPost (C : MembershipCode O) (w : ℕ) {N : ℕ} (ps' : List (Equiv.Perm (Fin N)))
    (F₂ : ℕ) (z u : Data (96 + bk C)) : Prop where
  keep : ∀ i : Fin (96 + bk C), i.val < 20 → i ≠ pP → i ≠ frontier → u.regs i = z.regs i
  cur : PermListAt w u.mem (u.regs pP) (prune O ps') (u.regs frontier)
  pP_eq : u.regs pP = F₂
  fr_eq : u.regs frontier = F₂ + 2 + 2 * ps'.length
  mem_eq : ∀ c < F₂, u.mem c = z.mem c

/-- **The second part of an iteration**: pruning the permutations of the Schreier generators
through the membership oracle (`PruneW`). -/
theorem middle_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (z : Data (96 + bk C))
    {N F₂ : ℕ} {ps' : List (Equiv.Perm (Fin N))} (hF : z.regs frontier = F₂)
    (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hps : PermListAt w z.mem (z.regs pC) ps' F₂)
    (hfit : Fits w (F₂ + PruneW.alloc C N ps'.length)) :
    ∃ u, ExecWithin w (middle C) z u (PruneW.time C N ps'.length + 8) ∧
      MidPost C w ps' F₂ z u := by
  obtain ⟨P1, hP1⟩ : ∃ p, z.regs pC = p := ⟨_, rfl⟩
  rw [hP1] at hps
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := qroles C
  unfold middle
  wram_exec [hP1, hbeta, hhalf, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  wram_call (PruneW.exec C hw (z₁.comap (pbank C)) (N := N) (ps := ps') (f := F₂)
      (by show z₁.regs qFr = F₂; subst hz₁; wram_simp)
      (by show z₁.regs qBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs qHalf = w / 2; subst hz₁; wram_simp)
      (by show PermListAt w z₁.mem (z₁.regs qPl) ps' F₂; rw [em₁]; subst hz₁; wram_simp; exact hps)
      hfit)
    renamed (pbank_injective C) with u₁ ⟨⟨hres₁, hout₁, -, -, hfr₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (96 + bk C), i.val < 96 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => pbank_ne C j i hi
  wram_exec [hres₁, hfr₁]
  refine ⟨fun i hi h₁ h₂ => ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₁ i (by omega)]
    subst hz₁
    wram_simp
  · wram_simp
    rw [← hfr₁]
    exact hout₁
  · wram_simp
  · wram_simp
  · wram_simp
    rw [hmem₁ c hc, em₁]

/-! #### The third part of an iteration -/

/-- **The state after the third part of an iteration** from `u` (frontier `F₃`, the product `a`
at `pA`, the orbit length `v` in `olen`): the own registers other than `tmp`, `frontier`, `pA`,
`kk` are unchanged; `kk` is incremented; the product `a v` is at `pA` (above `F₃`), ending below the
frontier; the frontier advanced by at most the allocations of `NatOfWord` and `NatMul`; memory
below `F₃` is unchanged. -/
structure BackPost {M : ℕ} (w : ℕ) (a v F₃ : ℕ) (u z : Data (96 + M)) : Prop where
  keep : ∀ i : Fin (96 + M), i.val < 20 → i ≠ tmp → i ≠ frontier → i ≠ pA → i ≠ kk →
    z.regs i = u.regs i
  kk_eq : z.regs kk = u.regs kk + 1
  acc : Holds w z.mem (z.regs pA) (a * v)
  acc_end : blockEnd w (z.regs pA) (a * v) ≤ z.regs frontier
  lo : F₃ ≤ z.regs pA
  hi : z.regs frontier ≤
    F₃ + NatOfWord.alloc (digitLen w v) + NatMul.alloc (digitLen w a) (digitLen w v)
  mem_eq : ∀ c < F₃, z.mem c = u.mem c

/-- **The third part of an iteration**: the orbit length as a block (`NatOfWord`), the product
with it (`NatMul`), and the next base point. -/
theorem back_exec {M w : ℕ} (hw : 2 ≤ w) (u : Data (96 + M)) {a v F₃ : ℕ}
    (hF : u.regs frontier = F₃) (hbeta : u.regs beta = radix w) (hv : u.regs olen = v)
    (h1 : u.regs one = 1) (hfv : Fits w v)
    (hA : Holds w u.mem (u.regs pA) a) (hAe : blockEnd w (u.regs pA) a ≤ F₃)
    (hkf : Fits w (u.regs kk + 1))
    (hfit : Fits w (F₃ + NatOfWord.alloc (digitLen w v) +
      NatMul.alloc (digitLen w a) (digitLen w v))) :
    ∃ z, ExecWithin w back u z
        (NatOfWord.time (digitLen w v) + NatMul.time (digitLen w a) (digitLen w v) + 16) ∧
      BackPost w a v F₃ u z := by
  obtain ⟨A0, hA0⟩ : ∃ p, u.regs pA = p := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ k, u.regs kk = k := ⟨_, rfl⟩
  rw [hA0] at hA hAe
  rw [hK0] at hkf
  have hAe' : A0 + 1 + digitLen w a ≤ F₃ := hAe
  have hfW : Fits w (F₃ + NatOfWord.alloc (digitLen w v)) := hfit.of_le (by omega)
  unfold back
  wram_exec [hv, hbeta, hF]
  refine WP.name fun u₁ hu₁ => ?_
  have em₁ : u₁.mem = u.mem := by subst hu₁; rfl
  have hv₁ : u₁.regs wVv = v := by subst hu₁; wram_simp
  wram_call (NatOfWord.exec hw (u₁.comap wbank) (f := F₃)
      (by show u₁.regs wBeta = radix w; subst hu₁; wram_simp)
      (by show u₁.regs wFr = F₃; subst hu₁; wram_simp)
      (by show Fits w (u₁.regs wVv); rw [hv₁]; exact hfv)
      (by show Fits w (F₃ + NatOfWord.alloc (digitLen w (u₁.regs wVv))); rw [hv₁]; exact hfW))
    renamed (fbank_injective _) with u₂ ⟨⟨hres₂, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', u₂.regs wFr = F' := ⟨_, rfl⟩
  have hv₁' : u₁.regs (wbank NatOfWord.vv) = v := hv₁
  rw [hv₁'] at hhold₂ hend₂ hhi₂
  rw [hF₄] at hend₂ hhi₂
  have k₂ : ∀ i : Fin (96 + M), i.val < 20 → u₂.regs i = u₁.regs i :=
    fun i hi => hframe₂ i fun j => fbank_ne _ j i (Or.inl hi)
  have u₂A : u₂.regs pA = A0 := by rw [k₂ pA (by simp)]; subst hu₁; wram_simp [hA0]
  have u₂beta : u₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hu₁; wram_simp [hbeta]
  have hA₂ : Holds w u₂.mem A0 a := hA.of_eqOn fun c _ hc => by
    rw [hmem₂ c (by omega), em₁]
  have hend₂' : blockEnd w F₃ v ≤ F₄ := hend₂
  have hend₂'' : F₃ + 1 + digitLen w v ≤ F₄ := hend₂
  have hAe₂ : blockEnd w A0 a ≤ F₄ := by
    show A0 + 1 + digitLen w a ≤ F₄
    omega
  have hfM : Fits w (F₄ + NatMul.alloc (digitLen w a) (digitLen w v)) := hfit.of_le (by omega)
  wram_exec [hres₂, hF₄, u₂A, u₂beta]
  refine WP.name fun u₃ hu₃ => ?_
  have em₃ : u₃.mem = u₂.mem := by subst hu₃; rfl
  wram_call (NatMul.exec hw (u₃.comap mbank) (A := a) (B := v) (f := F₄)
      (by show u₃.regs mBeta = radix w; subst hu₃; wram_simp)
      (by show u₃.regs mFr = F₄; subst hu₃; wram_simp)
      (by show Holds w u₃.mem (u₃.regs mPa) a; rw [em₃]; subst hu₃; wram_simp; exact hA₂)
      (by show blockEnd w (u₃.regs mPa) a ≤ F₄; subst hu₃; wram_simp; exact hAe₂)
      (by show Holds w u₃.mem (u₃.regs mPb) v; rw [em₃]; subst hu₃; wram_simp; exact hhold₂)
      (by show blockEnd w (u₃.regs mPb) v ≤ F₄; subst hu₃; wram_simp; exact hend₂')
      hfM)
    renamed (fbank_injective _) with u₄ ⟨⟨hres₄, hhold₄, hend₄, hhi₄, hmem₄, -, -, -⟩, hframe₄⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F', u₄.regs mFr = F' := ⟨_, rfl⟩
  rw [hF₅] at hend₄ hhi₄
  have k₄ : ∀ i : Fin (96 + M), i.val < 20 → u₄.regs i = u₃.regs i :=
    fun i hi => hframe₄ i fun j => fbank_ne _ j i (Or.inl hi)
  have u₄kk : u₄.regs kk = K0 := by
    rw [k₄ kk (by simp)]
    subst hu₃
    wram_simp
    rw [k₂ kk (by simp)]
    subst hu₁
    wram_simp [hK0]
  have u₄one : u₄.regs one = 1 := by
    rw [k₄ one (by simp)]
    subst hu₃
    wram_simp
    rw [k₂ one (by simp)]
    subst hu₁
    wram_simp [h1]
  wram_exec [hres₄, hF₅, u₄kk, u₄one]
  refine ⟨by rw [hv₁']; omega, fun i hi h₁ h₂ h₃ h₄ => ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₄ i hi]
    subst hu₃
    wram_simp
    rw [k₂ i hi]
    subst hu₁
    wram_simp
  · wram_simp [hK0]
  · wram_simp
    exact hhold₄
  · wram_simp
    exact hend₄
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem₄ c (by omega), em₃, hmem₂ c hc, em₁]

/-! #### The iterations -/

/-- **The invariant of the iterations** before the base point `k`, with current generators `ps`
and the product `a` of the orbit lengths so far: the preserved registers; `a` times the remaining
Level-F product is the order (`orderFrom`, `order_eq_orderFrom`); the generators are pruned
(`len_le`); memory below `f` is unchanged; the generators are at `pP` and the product at
`pA` (a block above `f`), below the frontier; and the frontier leaves room for the remaining
iterations within the total allocation `A`. -/
structure LoopInv (C : MembershipCode O) (w : ℕ) (x : Data (96 + bk C)) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (f A k : ℕ) (ps : List (Equiv.Perm (Fin N))) (a : ℕ)
    (y : Data (96 + bk C)) : Prop where
  pS_eq : y.regs pS = x.regs pS
  nn_eq : y.regs nn = N
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kk_eq : y.regs kk = k
  k_le : k ≤ N
  out_eq : a * orderFrom O ps ((List.finRange N).drop k) = order O S
  len_le : ps.length ≤ N * N
  mem_lt : ∀ c < f, y.mem c = x.mem c
  cur : PermListAt w y.mem (y.regs pP) ps (y.regs frontier)
  acc : Holds w y.mem (y.regs pA) a
  acc_end : blockEnd w (y.regs pA) a ≤ y.regs frontier
  acc_lo : f ≤ y.regs pA
  lo : f ≤ y.regs frontier
  hi : y.regs frontier + (N - k) * iterAlloc C N ≤ f + A

/-- **One iteration** at the base point `k < N`: the generators become
`prune O ((schreier ps β).map Prod.fst)` and the product is multiplied by the orbit length of
`β = k`, within `iterTime C N` instructions. -/
theorem body_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (96 + bk C)}
    {N f A : ℕ} {S : List (Equiv.Perm (Fin N))} (hfit : Fits w (f + A)) {k : ℕ}
    {ps : List (Equiv.Perm (Fin N))} {a : ℕ} {y : Data (96 + bk C)}
    (hy : LoopInv C w x S f A k ps a y) (hk : k < N) :
    ∃ z, ExecWithin w (body C) y z (iterTime C N) ∧
      LoopInv C w x S f A (k + 1) (prune O ((schreier ps ⟨k, hk⟩).map Prod.fst))
        (a * (orbitTransversal ps ⟨k, hk⟩).length) z := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have e : N - k = N - (k + 1) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul] at hhi
  -- sizes
  have hs : ps.length ≤ N * N := hy.len_le
  have hsch : (schreier ps ⟨k, hk⟩).length ≤ N * ps.length := by
    rw [length_schreier]
    exact Nat.mul_le_mul_right _ (length_orbitTransversal_le ps _)
  have hNs : N * ps.length ≤ N * (N * N) := Nat.mul_le_mul_left N hs
  have horb : (orbitTransversal ps ⟨k, hk⟩).length ≤ N := length_orbitTransversal_le ps _
  have hSA := schreier_alloc_mono N hs
  have hPA := prune_alloc_mono C N (show (schreier ps ⟨k, hk⟩).length ≤ N * (N * N) by omega)
  have hST := schreier_time_mono N hs
  have hPT := prune_time_mono C N (show (schreier ps ⟨k, hk⟩).length ≤ N * (N * N) by omega)
  have hIA : iterAlloc C N = SchreierW.alloc N (N * N) + (1 + N * (N * N)) +
      PruneW.alloc C N (N * (N * N)) + NatOfWord.alloc 3 + NatMul.alloc (N * N + 1) 3 := rfl
  have hSN : N ≤ SchreierW.alloc N (N * N) := by rw [SchreierW.alloc_eq]; nlinarith
  have hPA0 : 2 + 2 * (schreier ps ⟨k, hk⟩).length ≤
      PruneW.alloc C N (schreier ps ⟨k, hk⟩).length := by unfold PruneW.alloc; omega
  -- the first part
  have hcur : PermListAt w y.mem (y.regs pP) ps F := by rw [← hF]; exact hy.cur
  obtain ⟨z₁, hz₁, hp₁⟩ := front_exec y (N := N) (ps := ps) (β := ⟨k, hk⟩) hF hy.nn_eq
    hy.kk_eq hy.zero_eq hy.one_eq hcur (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
  have hfr₁ := hp₁.fr_eq
  have hlo₁ := hp₁.lo
  have hhi₁ := hp₁.hi
  rw [hF₂] at hfr₁
  have z₁beta : z₁.regs beta = radix w :=
    (hp₁.keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      hy.beta_eq
  have z₁half : z₁.regs half = w / 2 :=
    (hp₁.keep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      hy.half_eq
  have hconv : PermListAt w z₁.mem (z₁.regs pC) ((schreier ps ⟨k, hk⟩).map Prod.fst) F₂ := by
    rw [← hF₂]; exact hp₁.conv
  -- the second part
  obtain ⟨z₂, hz₂, hp₂⟩ := middle_exec C hw z₁ (N := N) hF₂ z₁beta z₁half hconv
    (hfit.of_le (by rw [List.length_map]; omega))
  obtain ⟨F₃, hF₃⟩ : ∃ F', z₂.regs frontier = F' := ⟨_, rfl⟩
  have hfr₂ := hp₂.fr_eq
  rw [hF₃, List.length_map] at hfr₂
  have k₂ : ∀ i : Fin (96 + bk C), i.val < 20 → i ≠ pP → i ≠ frontier → i ≠ pQ → i ≠ lq →
      i ≠ ls → i ≠ olen → i ≠ pC → z₂.regs i = y.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    (hp₂.keep i hi h₁ h₂).trans (hp₁.keep i hi h₃ h₂ h₄ h₅ h₆ h₇)
  have z₂beta : z₂.regs beta = radix w := (k₂ beta (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.beta_eq
  have z₂one : z₂.regs one = 1 := (k₂ one (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.one_eq
  have z₂kk : z₂.regs kk = k := (k₂ kk (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.kk_eq
  have z₂pA : z₂.regs pA = y.regs pA := k₂ pA (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
  have z₂olen : z₂.regs olen = (orbitTransversal ps ⟨k, hk⟩).length :=
    (hp₂.keep olen (by simp) (by simp) (by simp)).trans hp₁.olen_eq
  have m₂ : ∀ c < F, z₂.mem c = y.mem c := fun c hc => by
    rw [hp₂.mem_eq c (by omega), hp₁.mem_eq c hc]
  have hAe := hy.acc_end
  rw [hF] at hAe
  have hA₂ : Holds w z₂.mem (z₂.regs pA) a := by
    rw [z₂pA]
    exact hy.acc.of_eqOn fun c _ hc => m₂ c (by omega)
  have hAe₂ : blockEnd w (z₂.regs pA) a ≤ F₃ := by rw [z₂pA]; omega
  -- the third part
  have hfv : Fits w (orbitTransversal ps ⟨k, hk⟩).length := hfit.of_le (by omega)
  have hlv := digitLen_le_three hw hfv
  have hla := digitLen_le_of_mul_orderFrom hw O hy.out_eq
  have hWA : NatOfWord.alloc (digitLen w (orbitTransversal ps ⟨k, hk⟩).length) ≤
      NatOfWord.alloc 3 := by unfold NatOfWord.alloc; omega
  have hMA : NatMul.alloc (digitLen w a) (digitLen w (orbitTransversal ps ⟨k, hk⟩).length) ≤
      NatMul.alloc (N * N + 1) 3 := by unfold NatMul.alloc; omega
  obtain ⟨z₃, hz₃, hp₃⟩ := back_exec hw z₂ (a := a)
    (v := (orbitTransversal ps ⟨k, hk⟩).length) hF₃ z₂beta z₂olen z₂one hfv hA₂ hAe₂
    (by rw [z₂kk]; exact hfit.of_le (by omega)) (hfit.of_le (by omega))
  have hWT : NatOfWord.time (digitLen w (orbitTransversal ps ⟨k, hk⟩).length) ≤
      NatOfWord.time 3 := by unfold NatOfWord.time; omega
  have hMT := mul_time_mono (show digitLen w a ≤ N * N + 1 from hla)
    (show digitLen w (orbitTransversal ps ⟨k, hk⟩).length ≤ 3 from hlv)
  have hCT : PermProgToListW.time (N * ps.length) ≤ PermProgToListW.time (N * (N * N)) := by
    unfold PermProgToListW.time; omega
  have hhi₃ := hp₃.hi
  have hlo₃ := hp₃.lo
  have hend₃ : z₃.regs pA + 1 + digitLen w (a * (orbitTransversal ps ⟨k, hk⟩).length) ≤
      z₃.regs frontier := hp₃.acc_end
  have k₃ : ∀ i : Fin (96 + bk C), i.val < 20 → i ≠ pP → i ≠ frontier → i ≠ pQ → i ≠ lq →
      i ≠ ls → i ≠ olen → i ≠ pC → i ≠ tmp → i ≠ pA → i ≠ kk → z₃.regs i = y.regs i :=
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
      (hp₃.keep i hi h₈ h₂ h₉ h₁₀).trans (k₂ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  have z₃pP : z₃.regs pP = F₂ := (hp₃.keep pP (by simp) (by simp) (by simp) (by simp)
    (by simp)).trans hp₂.pP_eq
  have m₃ : ∀ c < F₃, z₃.mem c = z₂.mem c := hp₃.mem_eq
  unfold body
  wram_exec
  refine WP.of_execWithin hz₁ ?_
  wram_exec
  refine WP.of_execWithin hz₂ ?_
  refine WP.of_execWithin hz₃ ?_
  refine ⟨by unfold iterTime; rw [List.length_map]; omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, length_prune_le_sq O _, fun c hc => ?_, ?_,
    hp₃.acc, hp₃.acc_end, by omega, by omega, by omega⟩
  · exact (k₃ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).trans hy.pS_eq
  · exact (k₃ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).trans hy.nn_eq
  · exact (k₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).trans hy.beta_eq
  · exact (k₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).trans hy.half_eq
  · exact (k₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).trans hy.one_eq
  · exact (k₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).trans hy.zero_eq
  · rw [hp₃.kk_eq, z₂kk]
  · rw [← hy.out_eq, orderFrom_drop O ps hk, Nat.mul_assoc]
  · rw [m₃ c (by omega), m₂ c (by omega), hy.mem_lt c hc]
  · rw [z₃pP]
    have h := hp₂.cur
    rw [hp₂.pP_eq, hF₃] at h
    exact (h.mono_mem m₃).mono (by omega)

/-- The start: the pruned input generators at `f` and the product `1` above them satisfy the
invariant before the base point `0`. -/
theorem init_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (96 + bk C)) {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc C N S.length)) :
    ∃ y, ExecWithin w (init C) x y (PruneW.time C N S.length + NatOfWord.time 1 + 20) ∧
      LoopInv C w x S f (alloc C N S.length) 0 (prune O S) 1 y := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  rw [hP0] at hS
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := qroles C
  have hal : alloc C N S.length = PruneW.alloc C N S.length + NatOfWord.alloc 1 +
      N * iterAlloc C N := rfl
  have hPA0 : 2 + 2 * S.length ≤ PruneW.alloc C N S.length := by unfold PruneW.alloc; omega
  have h1len : digitLen w 1 ≤ 1 := by
    have := digitLen_le_log hw 1
    rwa [Nat.log_one_right] at this
  have hWA : NatOfWord.alloc (digitLen w 1) ≤ NatOfWord.alloc 1 := by
    unfold NatOfWord.alloc; omega
  have hWT : NatOfWord.time (digitLen w 1) ≤ NatOfWord.time 1 := by
    unfold NatOfWord.time; omega
  have h1 : Fits w 1 := hfit.of_le (by unfold NatOfWord.alloc at hal; omega)
  unfold init
  wram_exec [hP0, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PruneW.exec C hw (x₁.comap (pbank C)) (N := N) (ps := S) (f := f)
      (by show x₁.regs qFr = f; subst hx₁; wram_simp)
      (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs qPl) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      (hfit.of_le (by omega)))
    renamed (pbank_injective C) with u₁ ⟨⟨hres₁, hout₁, -, -, hfr₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (96 + bk C), i.val < 96 → u₁.regs i = x₁.regs i :=
    fun i hi => hframe₁ i fun j => pbank_ne C j i hi
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hx₁; wram_simp
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hx₁; wram_simp [hbeta]
  have hout₁' : PermListAt w u₁.mem f (prune O S) (f + 2 + 2 * S.length) := by
    rw [← hfr₁]; exact hout₁
  have hfW : Fits w (f + 2 + 2 * S.length + NatOfWord.alloc (digitLen w 1)) :=
    hfit.of_le (by omega)
  wram_exec [hres₁, hfr₁, u₁one, u₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = u₁.mem := by subst hx₂; rfl
  have hv₂ : x₂.regs wVv = 1 := by subst hx₂; wram_simp
  wram_call (NatOfWord.exec hw (x₂.comap wbank) (f := f + 2 + 2 * S.length)
      (by show x₂.regs wBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs wFr = f + 2 + 2 * S.length; subst hx₂; wram_simp)
      (by show Fits w (x₂.regs wVv); rw [hv₂]; exact h1)
      (by show Fits w (f + 2 + 2 * S.length + NatOfWord.alloc (digitLen w (x₂.regs wVv)))
          rw [hv₂]; exact hfW))
    renamed (fbank_injective _) with u₂ ⟨⟨hres₂, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', u₂.regs wFr = F' := ⟨_, rfl⟩
  have hv₂' : x₂.regs (wbank NatOfWord.vv) = 1 := hv₂
  rw [hv₂'] at hhold₂ hend₂ hhi₂
  rw [hF₂] at hend₂ hhi₂
  have hend₂' : f + 2 + 2 * S.length + 1 + digitLen w 1 ≤ F₂ := hend₂
  have k₂ : ∀ i : Fin (96 + bk C), i.val < 20 → u₂.regs i = x₂.regs i :=
    fun i hi => hframe₂ i fun j => fbank_ne _ j i (Or.inl hi)
  wram_exec [hres₂, hF₂]
  refine ⟨by rw [hv₂']; omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, Nat.zero_le _, ?_, length_prune_le_sq O S,
    fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [k₂ pS (by simp)]
    subst hx₂
    wram_simp
    rw [k₁ pS (by simp)]
    subst hx₁
    wram_simp [hP0]
  · wram_simp
    rw [k₂ nn (by simp)]
    subst hx₂
    wram_simp
    rw [k₁ nn (by simp)]
    subst hx₁
    wram_simp [hn]
  · wram_simp
    rw [k₂ beta (by simp)]
    subst hx₂
    wram_simp [u₁beta]
  · wram_simp
    rw [k₂ half (by simp)]
    subst hx₂
    wram_simp
    rw [k₁ half (by simp)]
    subst hx₁
    wram_simp [hhalf]
  · wram_simp
    rw [k₂ one (by simp)]
    subst hx₂
    wram_simp [u₁one]
  · wram_simp
    rw [k₂ zero (by simp)]
    subst hx₂
    wram_simp
    rw [k₁ zero (by simp)]
    subst hx₁
    wram_simp
  · rw [List.drop_zero, Nat.one_mul, order_eq_orderFrom]
  · wram_simp
    rw [hmem₂ c (by omega), em₂, hmem₁ c hc, em₁]
  · wram_simp
    rw [k₂ pP (by simp)]
    subst hx₂
    wram_simp
    exact (hout₁'.mono_mem fun c hc => by rw [hmem₂ c hc, em₂]).mono (by omega)
  · wram_simp
    exact hhold₂
  · wram_simp
    exact hend₂
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    omega

/-- **The order of a permutation group** (refines `PermGroup.order` exactly). With the word size
`w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, generators `S` of degree `N` at `pS`
(`PermListAt`) below the frontier `f`, `N` in `nn`, and `f + alloc C N |S|` fitting a word, the
program computes the chain of `PermGroup.order` through the base points `0, …, N - 1`: the
generators evolve as `prune O S`, then `prune O ((schreier ps β).map Prod.fst)` (`SchreierW`,
`PermProgToListW`, `PruneW` with the membership code `C`), and the orbit lengths are multiplied as
a bignum (`NatOfWord`, `NatMul`). It writes the block of `order O S` (`= |⟨S⟩|`, `order_eq_card`)
at the address left in `res`, inside `[f, frontier)`, within `time C N |S|` instructions; the
frontier ends at most at `f + alloc C N |S|`; memory below `f` and the registers `pS`, `nn`,
`beta`, `half` are unchanged. No reserved cell is written after an oracle call: every output array
is allocated at the frontier after the calls that precede it. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (96 + bk C)) {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc C N S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length) ∧
      Holds w y.mem (y.regs res) (order O S) ∧ f ≤ y.regs res ∧
      blockEnd w (y.regs res) (order O S) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C N S.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pS = x.regs pS ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨y₀, hy₀, hI₀⟩ := init_exec C hw x hf hn hbeta hhalf hS hfit
  obtain ⟨y₁, hy₁, ⟨ps, a, hI₁⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := nn)
    (body := body C) (N := N) (T := iterTime C N)
    (fun k y => ∃ (ps : List (Equiv.Perm (Fin N))) (a : ℕ),
      LoopInv C w x S f (alloc C N S.length) k ps a y)
    (fun y h => by obtain ⟨_, _, h⟩ := h; exact h.nn_eq)
    (fun y h hlt => by
      obtain ⟨ps, a, h⟩ := h
      obtain ⟨z, hz, hz'⟩ := body_exec C hw hfit h hlt
      exact ⟨z, hz, ⟨_, _, hz'⟩, hz'.kk_eq⟩)
    (by rw [hI₀.kk_eq]; exact Nat.zero_le _) ⟨_, _, by rw [hI₀.kk_eq]; exact hI₀⟩
  rw [hI₀.kk_eq, Nat.sub_zero] at hy₁
  have hord : a = order O S := by
    have h := hI₁.out_eq
    rwa [orderFrom_drop_self, Nat.mul_one] at h
  rw [hord] at hI₁
  have hhi := hI₁.hi
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hhi
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.seq (WP.of_execWithin (c := loop C) hy₁ ?_)
  wram_exec
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hI₁.acc
  · wram_simp
    exact hI₁.acc_lo
  · wram_simp
    exact hI₁.acc_end
  · wram_simp
    exact hhi
  · wram_simp
    exact hI₁.mem_lt c hc
  · wram_simp
    exact hI₁.pS_eq
  · wram_simp
    exact hI₁.nn_eq
  · wram_simp
    exact hI₁.beta_eq
  · wram_simp
    exact hI₁.half_eq

/-- **The order on renamed registers.** `OrderW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (96 + bk C) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {S : List (Equiv.Perm (Fin N))}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hfit : Fits w (f + alloc C N S.length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N S.length) ∧
      Holds w y.mem (y.regs (g res)) (order O S) ∧ f ≤ y.regs (g res) ∧
      blockEnd w (y.regs (g res)) (order O S) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc C N S.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pS) = x.regs (g pS) ∧ y.regs (g nn) = N ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hn hbeta hhalf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-! #### Closed-form bounds -/

/-- **One iteration in closed form**: `N³ (C.c (N + N³ + 1))^C.c + 900 (N + 1)⁴`. -/
theorem iterTime_le (C : MembershipCode O) (N : ℕ) :
    iterTime C N ≤ N ^ 3 * citedPolyBound C.c (N + N ^ 3) + 900 * (N + 1) ^ 4 := by
  calc iterTime C N
      ≤ iterTime C N + (666 * N ^ 4 + 3171 * N ^ 3 + 5344 * N ^ 2 + 3548 * N + 593) :=
        Nat.le_add_right _ _
    _ = N ^ 3 * citedPolyBound C.c (N + N ^ 3) + 900 * (N + 1) ^ 4 := by
        unfold iterTime PermProgToListW.time PruneW.time PruneW.bodyTime NatOfWord.time
          NatMul.time
        rw [SchreierW.time_eq, show N * (N * N) = N ^ 3 by ring]
        ring

/-- **The cells of one iteration in closed form**: `(C.c (N + N³ + 1))^C.c + 100 (N + 1)⁴`. -/
theorem iterAlloc_le (C : MembershipCode O) (N : ℕ) :
    iterAlloc C N ≤ citedPolyBound C.c (N + N ^ 3) + 100 * (N + 1) ^ 4 := by
  calc iterAlloc C N
      ≤ iterAlloc C N + (73 * N ^ 4 + 363 * N ^ 3 + 592 * N ^ 2 + 384 * N + 84) :=
        Nat.le_add_right _ _
    _ = citedPolyBound C.c (N + N ^ 3) + 100 * (N + 1) ^ 4 := by
        unfold iterAlloc PruneW.alloc NatOfWord.alloc NatMul.alloc
        rw [SchreierW.alloc_eq, show N * (N * N) = N ^ 3 by ring]
        ring

/-- **The instruction bound in closed form**: polynomial in the degree `N`, the number `s` of
generators and the bound `(C.c (N + s + N³ + 1))^C.c` of the membership contract at size
`N + s + N³` (every call has at most `N³` Schreier generators, `length_prune_le_sq`). -/
theorem time_le (C : MembershipCode O) (N s : ℕ) :
    time C N s ≤ (s + N ^ 4 + 1) * (citedPolyBound C.c (N + s + N ^ 3) + 1000 * (N + 1) ^ 5) := by
  have hB1 := membership_citedPolyBound_le C.c (show N + s ≤ N + s + N ^ 3 by omega)
  have hB2 := membership_citedPolyBound_le C.c (show N + N ^ 3 ≤ N + s + N ^ 3 by omega)
  have hI := iterTime_le C N
  obtain ⟨d, hd⟩ : ∃ d, (N + 1) ^ 4 = 1 + d :=
    ⟨(N + 1) ^ 4 - 1, by have := Nat.one_le_pow 4 (N + 1) (by omega); omega⟩
  have h5 : (N + 1) ^ 5 = (N + 1) * (1 + d) := by rw [pow_succ, hd, Nat.mul_comm]
  rw [hd] at hI
  rw [h5]
  generalize citedPolyBound C.c (N + s + N ^ 3) = B at hB1 hB2 ⊢
  have hT : time C N s ≤ s * (B + 20) + 63 + N * (N ^ 3 * B + 900 * (1 + d) + 2) := by
    unfold time PruneW.time PruneW.bodyTime NatOfWord.time
    have e1 : s * (citedPolyBound C.c (N + s) + 18 + 2) ≤ s * (B + 20) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : N * (iterTime C N + 2) ≤ N * (N ^ 3 * B + 900 * (1 + d) + 2) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (N ^ 3) hB2; omega)
    omega
  have key : s * (B + 20) + 63 + N * (N ^ 3 * B + 900 * (1 + d) + 2) +
      (1000 * s * N * d + 1000 * s * N + 1000 * s * d + 980 * s + 1000 * N ^ 5 * d +
        1000 * N ^ 5 + 1000 * N ^ 4 * d + 1000 * N ^ 4 + 100 * N * d + 98 * N + B + 1000 * d +
        937) =
      (s + N ^ 4 + 1) * (B + 1000 * ((N + 1) * (1 + d))) := by ring
  omega

/-- **The cells in closed form**: polynomial in `N`, `s` and the bound of the membership contract
at size `N + s + N³`. -/
theorem alloc_le (C : MembershipCode O) (N s : ℕ) :
    alloc C N s ≤ (s + N + 1) * (citedPolyBound C.c (N + s + N ^ 3) + 100 * (N + 1) ^ 5) := by
  have hB1 := membership_citedPolyBound_le C.c (show N + s ≤ N + s + N ^ 3 by omega)
  have hB2 := membership_citedPolyBound_le C.c (show N + N ^ 3 ≤ N + s + N ^ 3 by omega)
  have hI := iterAlloc_le C N
  obtain ⟨d, hd⟩ : ∃ d, (N + 1) ^ 4 = 1 + d :=
    ⟨(N + 1) ^ 4 - 1, by have := Nat.one_le_pow 4 (N + 1) (by omega); omega⟩
  have h5 : (N + 1) ^ 5 = (N + 1) * (1 + d) := by rw [pow_succ, hd, Nat.mul_comm]
  rw [hd] at hI
  rw [h5]
  generalize citedPolyBound C.c (N + s + N ^ 3) = B at hB1 hB2 ⊢
  have hT : alloc C N s ≤ 4 + 2 * s + B + N * (B + 100 * (1 + d)) := by
    unfold alloc PruneW.alloc NatOfWord.alloc
    have e2 : N * iterAlloc C N ≤ N * (B + 100 * (1 + d)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have key : 4 + 2 * s + B + N * (B + 100 * (1 + d)) +
      (100 * s * N * d + 100 * s * N + s * B + 100 * s * d + 98 * s + 100 * N ^ 2 * d +
        100 * N ^ 2 + 100 * N * d + 100 * N + 100 * d + 96) =
      (s + N + 1) * (B + 100 * ((N + 1) * (1 + d))) := by ring
  omega

end OrderW

/-! ### The test of Lemma 10 for alternating factors -/

section AltTestLevelF

open Algorithm Algorithm.AltFactors

variable {N : ℕ}

/-- **The test of Lemma 10 as a word**: `0` if the degree `t` computed by [LST26] is below `7`,
and otherwise `1` iff `order X / order gR = t! / 2`. -/
theorem isAltTest_toNat (OM : MembershipOracle) (OQ : SimpleQuotientRepOracle)
    (X gR : List (Equiv.Perm (Fin N))) :
    (isAltTest OM OQ X gR).toNat =
      if (OQ.run X gR).1 < 7 then 0 else
        if PermGroup.order OM X / PermGroup.order OM gR = (OQ.run X gR).1.factorial / 2 then 1
        else 0 := by
  unfold isAltTest orderQuot repDeg
  by_cases h7 : (OQ.run X gR).1 < 7
  · have h7' : ¬7 ≤ (OQ.run X gR).1 := by omega
    simp [h7, h7']
  · have h7' : 7 ≤ (OQ.run X gR).1 := by omega
    by_cases hq : PermGroup.order OM X / PermGroup.order OM gR = (OQ.run X gR).1.factorial / 2
    · simp [h7, h7', hq]
    · simp [h7, h7', hq]

/-- `log₂ j! ≤ j²`. -/
theorem log_factorial_le_sq (j : ℕ) : Nat.log 2 j.factorial ≤ j * j := by
  have h1 : j.factorial ≤ 2 ^ (j * j) :=
    (Nat.factorial_le_pow j).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le j)
  calc Nat.log 2 j.factorial ≤ Nat.log 2 (2 ^ (j * j)) := Nat.log_mono_right h1
    _ = j * j := Nat.log_pow (by norm_num) _

/-- `j!` has at most `t² + 1` digits for `j ≤ t`. -/
theorem digitLen_factorial_le {w : ℕ} (hw : 2 ≤ w) {j t : ℕ} (hj : j ≤ t) :
    digitLen w j.factorial ≤ t * t + 1 := by
  have h1 := digitLen_le_log hw j.factorial
  have h2 := log_factorial_le_sq j
  have h3 : j * j ≤ t * t := Nat.mul_le_mul hj hj
  omega

/-- An order has at most `N² + 1` digits. -/
theorem digitLen_permOrder_le {w : ℕ} (hw : 2 ≤ w) (OM : MembershipOracle)
    (S : List (Equiv.Perm (Fin N))) : digitLen w (PermGroup.order OM S) ≤ N * N + 1 := by
  have h1 := digitLen_le_log hw (PermGroup.order OM S)
  have h2 := log_permOrder_le OM S
  omega

/-- An order is positive. -/
theorem permOrder_pos (OM : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    0 < PermGroup.order OM S := by
  rw [PermGroup.order_eq_card]
  exact Nat.card_pos

end AltTestLevelF

namespace IsAltTestW

open Algorithm Algorithm.AltFactors

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The size of the bank shared by `OrderW` and the [LST26] code. -/
def bkA (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : ℕ :=
  (96 + OrderW.bk CM) + CQ.r

/-- Input: the address of the generators `X` (`PermListAt`; preserved). -/
abbrev pX {K : ℕ} : Fin (48 + K) := ⟨0, by omega⟩
/-- Input: the address of the generators `gR` (`PermListAt`; preserved). -/
abbrev pR {K : ℕ} : Fin (48 + K) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn {K : ℕ} : Fin (48 + K) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {K : ℕ} : Fin (48 + K) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {K : ℕ} : Fin (48 + K) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier {K : ℕ} : Fin (48 + K) := ⟨5, by omega⟩
/-- Output: `1` if the test holds and `0` otherwise. -/
abbrev flag {K : ℕ} : Fin (48 + K) := ⟨6, by omega⟩
/-- The degree `t` computed by [LST26]. -/
abbrev tdeg {K : ℕ} : Fin (48 + K) := ⟨7, by omega⟩
/-- The address of `order X`. -/
abbrev pA {K : ℕ} : Fin (48 + K) := ⟨8, by omega⟩
/-- The address of `order gR`. -/
abbrev pB {K : ℕ} : Fin (48 + K) := ⟨9, by omega⟩
/-- The address of the quotient of the orders. -/
abbrev pQ {K : ℕ} : Fin (48 + K) := ⟨10, by omega⟩
/-- The address of the factorial computed so far. -/
abbrev pF {K : ℕ} : Fin (48 + K) := ⟨11, by omega⟩
/-- Loop index of the factorial. -/
abbrev kk {K : ℕ} : Fin (48 + K) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev tmp {K : ℕ} : Fin (48 + K) := ⟨13, by omega⟩
/-- The result of the comparison. -/
abbrev ord {K : ℕ} : Fin (48 + K) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one {K : ℕ} : Fin (48 + K) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero {K : ℕ} : Fin (48 + K) := ⟨16, by omega⟩
/-- Constant seven. -/
abbrev seven {K : ℕ} : Fin (48 + K) := ⟨17, by omega⟩
/-- The next factor `kk + 1`. -/
abbrev k1 {K : ℕ} : Fin (48 + K) := ⟨18, by omega⟩

/-- The bank shared by `NatDivMod` (27 registers), `NatShr1`, `NatCmp`, `NatOfWord`, `NatMul`:
register `j` is register `20 + j`. -/
def xbank {K k : ℕ} (hk : k ≤ 27) (j : Fin k) : Fin (48 + K) :=
  ⟨20 + j.val, by have := j.2; omega⟩

/-- The bank shared by `OrderW` and the [LST26] code: register `j` is register `48 + j`. -/
def obank {K k : ℕ} (hk : k ≤ K) (j : Fin k) : Fin (48 + K) :=
  ⟨48 + j.val, by have := j.2; omega⟩

/-- `OrderW` fits the shared bank. -/
theorem leO (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    96 + OrderW.bk CM ≤ bkA CM CQ := by
  unfold bkA; omega

/-- The [LST26] code fits the shared bank. -/
theorem leQ (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : CQ.r ≤ bkA CM CQ := by
  unfold bkA; omega

/-- `NatDivMod` in the bank. -/
abbrev dbank {K : ℕ} : Fin 27 → Fin (48 + K) := xbank le_rfl
/-- `NatShr1` in the bank. -/
abbrev hbank {K : ℕ} : Fin 16 → Fin (48 + K) := xbank (by norm_num)
/-- `NatCmp` in the bank. -/
abbrev cbank {K : ℕ} : Fin 12 → Fin (48 + K) := xbank (by norm_num)
/-- `NatOfWord` in the bank. -/
abbrev wbank {K : ℕ} : Fin 10 → Fin (48 + K) := xbank (by norm_num)
/-- `NatMul` in the bank. -/
abbrev mbank {K : ℕ} : Fin 25 → Fin (48 + K) := xbank (by norm_num)

/-- Bank register `NatDivMod.pa`. -/
abbrev dA {K : ℕ} : Fin (48 + K) := dbank NatDivMod.pa
/-- Bank register `NatDivMod.pb`. -/
abbrev dB {K : ℕ} : Fin (48 + K) := dbank NatDivMod.pb
/-- Bank register `NatDivMod.beta`. -/
abbrev dBeta {K : ℕ} : Fin (48 + K) := dbank NatDivMod.beta
/-- Bank register `NatDivMod.half`. -/
abbrev dHalf {K : ℕ} : Fin (48 + K) := dbank NatDivMod.half
/-- Bank register `NatDivMod.frontier`. -/
abbrev dF {K : ℕ} : Fin (48 + K) := dbank NatDivMod.frontier
/-- Bank register `NatDivMod.resq`. -/
abbrev dResq {K : ℕ} : Fin (48 + K) := dbank NatDivMod.resq
/-- Bank register `NatShr1.pa`. -/
abbrev hA {K : ℕ} : Fin (48 + K) := hbank NatShr1.pa
/-- Bank register `NatShr1.beta`. -/
abbrev hBeta {K : ℕ} : Fin (48 + K) := hbank NatShr1.beta
/-- Bank register `NatShr1.frontier`. -/
abbrev hFr {K : ℕ} : Fin (48 + K) := hbank NatShr1.frontier
/-- Bank register `NatShr1.res`. -/
abbrev hRes {K : ℕ} : Fin (48 + K) := hbank NatShr1.res
/-- Bank register `NatCmp.pa`. -/
abbrev cA {K : ℕ} : Fin (48 + K) := cbank NatCmp.pa
/-- Bank register `NatCmp.pb`. -/
abbrev cB {K : ℕ} : Fin (48 + K) := cbank NatCmp.pb
/-- Bank register `NatCmp.ord`. -/
abbrev cOrd {K : ℕ} : Fin (48 + K) := cbank NatCmp.ord
/-- Bank register `NatOfWord.vv`. -/
abbrev wVv {K : ℕ} : Fin (48 + K) := wbank NatOfWord.vv
/-- Bank register `NatOfWord.beta`. -/
abbrev wBeta {K : ℕ} : Fin (48 + K) := wbank NatOfWord.beta
/-- Bank register `NatOfWord.frontier`. -/
abbrev wFr {K : ℕ} : Fin (48 + K) := wbank NatOfWord.frontier
/-- Bank register `NatOfWord.res`. -/
abbrev wRes {K : ℕ} : Fin (48 + K) := wbank NatOfWord.res
/-- Bank register `NatMul.pa`. -/
abbrev mPa {K : ℕ} : Fin (48 + K) := mbank NatMul.pa
/-- Bank register `NatMul.pb`. -/
abbrev mPb {K : ℕ} : Fin (48 + K) := mbank NatMul.pb
/-- Bank register `NatMul.beta`. -/
abbrev mBeta {K : ℕ} : Fin (48 + K) := mbank NatMul.beta
/-- Bank register `NatMul.frontier`. -/
abbrev mFr {K : ℕ} : Fin (48 + K) := mbank NatMul.frontier
/-- Bank register `NatMul.res`. -/
abbrev mRes {K : ℕ} : Fin (48 + K) := mbank NatMul.res

section Roles

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- `OrderW` in the shared bank. -/
abbrev obankO : Fin (96 + OrderW.bk CM) → Fin (48 + bkA CM CQ) := obank (leO CM CQ)
/-- The [LST26] code in the shared bank. -/
abbrev obankQ : Fin CQ.r → Fin (48 + bkA CM CQ) := obank (leQ CM CQ)

/-- Bank register `OrderW.pS`. -/
abbrev oS : Fin (48 + bkA CM CQ) := obankO OrderW.pS
/-- Bank register `OrderW.nn`. -/
abbrev oN : Fin (48 + bkA CM CQ) := obankO OrderW.nn
/-- Bank register `OrderW.beta`. -/
abbrev oB : Fin (48 + bkA CM CQ) := obankO OrderW.beta
/-- Bank register `OrderW.half`. -/
abbrev oH : Fin (48 + bkA CM CQ) := obankO OrderW.half
/-- Bank register `OrderW.frontier`. -/
abbrev oF : Fin (48 + bkA CM CQ) := obankO OrderW.frontier
/-- Bank register `OrderW.res`. -/
abbrev oRes : Fin (48 + bkA CM CQ) := obankO OrderW.res
/-- Bank register `CQ.pG`. -/
abbrev rG : Fin (48 + bkA CM CQ) := obankQ CQ.pG
/-- Bank register `CQ.pK`. -/
abbrev rK : Fin (48 + bkA CM CQ) := obankQ CQ.pK
/-- Bank register `CQ.beta`. -/
abbrev rB : Fin (48 + bkA CM CQ) := obankQ CQ.beta
/-- Bank register `CQ.half`. -/
abbrev rH : Fin (48 + bkA CM CQ) := obankQ CQ.half
/-- Bank register `CQ.frontier`. -/
abbrev rF : Fin (48 + bkA CM CQ) := obankQ CQ.frontier
/-- Bank register `CQ.res`. -/
abbrev rRes : Fin (48 + bkA CM CQ) := obankQ CQ.res

end Roles

/-- [LST26] in its bank. -/
def repCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (48 + bkA CM CQ) := CQ.code.rename obankQ
/-- `OrderW` in its bank. -/
def orderCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (48 + bkA CM CQ) := (OrderW.program CM).rename obankO
/-- `NatDivMod` in its bank. -/
def divCode {K : ℕ} : Code .standard (48 + K) := NatDivMod.program.rename dbank
/-- `NatShr1` in its bank. -/
def shrCode {K : ℕ} : Code .standard (48 + K) := NatShr1.program.rename hbank
/-- `NatCmp` in its bank. -/
def cmpCode {K : ℕ} : Code .standard (48 + K) := NatCmp.program.rename cbank
/-- `NatOfWord` in its bank. -/
def wordCode {K : ℕ} : Code .standard (48 + K) := NatOfWord.program.rename wbank
/-- `NatMul` in its bank. -/
def mulCode {K : ℕ} : Code .standard (48 + K) := NatMul.program.rename mbank

/-- The degree `t` from [LST26] (read at once: the output is not used afterwards). -/
def repPart (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (48 + bkA CM CQ) := ram[
  one ← #1; zero ← #0; seven ← #7;
  rG ← pX; rK ← pR; rB ← beta; rH ← half; rF ← frontier; ⟪repCode CM CQ⟫;
  tmp ← rRes; tdeg ← *tmp; frontier ← rF ]

/-- `order X` (`OrderW`). -/
def ordX (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (48 + bkA CM CQ) := ram[
  oS ← pX; oN ← nn; oB ← beta; oH ← half; oF ← frontier; ⟪orderCode CM CQ⟫; pA ← oRes;
  frontier ← oF ]

/-- `order gR` (`OrderW`). -/
def ordR (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (48 + bkA CM CQ) := ram[
  oS ← pR; oN ← nn; oB ← beta; oH ← half; oF ← frontier; ⟪orderCode CM CQ⟫; pB ← oRes;
  frontier ← oF ]

/-- `order X / order gR` (`NatDivMod`). -/
def divPart {K : ℕ} : Code .standard (48 + K) := ram[
  dA ← pA; dB ← pB; dBeta ← beta; dHalf ← half; dF ← frontier; ⟪divCode⟫; pQ ← dResq;
  frontier ← dF ]

/-- The factorial starts at `0! = 1`. -/
def factInit {K : ℕ} : Code .standard (48 + K) := ram[
  wVv ← one; wBeta ← beta; wFr ← frontier; ⟪wordCode⟫; pF ← wRes; frontier ← wFr; kk ← #0 ]

/-- `(kk + 1)! = kk! · (kk + 1)` (`NatOfWord`, `NatMul`). -/
def factBody {K : ℕ} : Code .standard (48 + K) := ram[
  k1 ← kk + one; wVv ← k1; wBeta ← beta; wFr ← frontier; ⟪wordCode⟫; tmp ← wRes;
  frontier ← wFr; mPa ← pF; mPb ← tmp; mBeta ← beta; mFr ← frontier; ⟪mulCode⟫; pF ← mRes;
  frontier ← mFr; kk ← kk + one ]

/-- The factorial `t!` of the degree. -/
def factLoop {K : ℕ} : Code .standard (48 + K) := .loop (.lt kk tdeg) factBody

/-- `t! / 2` (`NatShr1`) and the comparison with the quotient of the orders (`NatCmp`). -/
def tailPart {K : ℕ} : Code .standard (48 + K) := ram[
  hA ← pF; hBeta ← beta; hFr ← frontier; ⟪shrCode⟫; tmp ← hRes; frontier ← hFr;
  cA ← pQ; cB ← tmp; ⟪cmpCode⟫; ord ← cOrd ]

/-- The flag: `0` if `t < 7`, and otherwise `1` iff the comparison found equality. -/
def flagCode {K : ℕ} : Code .standard (48 + K) := ram[
  if tdeg < seven then [ flag ← zero ] else [
    if ord = one then [ flag ← one ] else [ flag ← zero ] ] ]

/-- **The test of Lemma 10** (refines `isAltTest`): the degree `t` from [LST26], the orders of
`⟨X⟩` and `⟨gR⟩` (`OrderW`), their quotient, `t! / 2`, and the comparison. -/
def program (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (48 + bkA CM CQ) := ram[
  ⟪repPart CM CQ⟫; ⟪ordX CM CQ⟫; ⟪ordR CM CQ⟫; ⟪divPart⟫; ⟪factInit⟫; ⟪factLoop⟫;
  ⟪tailPart⟫; ⟪flagCode⟫ ]

/-! #### Costs -/

/-- The instruction bound of one step of the factorial, for factors up to `t`. -/
def factIterTime (t : ℕ) : ℕ := NatOfWord.time 3 + NatMul.time (t * t + 1) 3 + 20

/-- The cells allocated by one step of the factorial, for factors up to `t`. -/
def factIterAlloc (t : ℕ) : ℕ := NatOfWord.alloc 3 + NatMul.alloc (t * t + 1) 3

/-- **The instruction bound** for degree `N`, `sX` and `sR` generators, with
`T = (CQ.c (N + sX + sR + 1))^CQ.c` the bound of [LST26] (which bounds the degree `t`): the call,
the two orders, the division (at most `N² + 1` bits and digits, `digitLen_permOrder_le`), the
factorial (`t ≤ T` steps of at most `T² + 1` digits, `digitLen_factorial_le`), the halving and the
comparison. -/
def time (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N sX sR : ℕ) : ℕ :=
  citedPolyBound CQ.c (N + sX + sR) + OrderW.time CM N sX + OrderW.time CM N sR +
    NatDivMod.time (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.time 1 +
    citedPolyBound CQ.c (N + sX + sR) * (factIterTime (citedPolyBound CQ.c (N + sX + sR)) + 2) +
    NatShr1.time (citedPolyBound CQ.c (N + sX + sR) * citedPolyBound CQ.c (N + sX + sR) + 1) +
    NatCmp.time (N * N + 1)
      (citedPolyBound CQ.c (N + sX + sR) * citedPolyBound CQ.c (N + sX + sR) + 1) + 100

/-- **The cells allocated** for degree `N` and `sX`, `sR` generators. -/
def alloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N sX sR : ℕ) : ℕ :=
  citedPolyBound CQ.c (N + sX + sR) + OrderW.alloc CM N sX + OrderW.alloc CM N sR +
    NatDivMod.alloc (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.alloc 1 +
    citedPolyBound CQ.c (N + sX + sR) * factIterAlloc (citedPolyBound CQ.c (N + sX + sR)) +
    NatShr1.alloc (citedPolyBound CQ.c (N + sX + sR) * citedPolyBound CQ.c (N + sX + sR) + 1)

/-! #### Registers -/

/-- The fixed bank is not among the own registers nor in the shared bank. -/
theorem xbank_ne {K k : ℕ} (hk : k ≤ 27) (j : Fin k) (i : Fin (48 + K))
    (hi : i.val < 20 ∨ 48 ≤ i.val) : xbank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [xbank] at h₁
  omega

/-- The fixed bank is injective. -/
theorem xbank_injective {K k : ℕ} (hk : k ≤ 27) : (xbank (K := K) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [xbank] at this
  exact Fin.ext (by omega)

/-- The shared bank is not among the registers below `48`. -/
theorem obank_ne {K k : ℕ} (hk : k ≤ K) (j : Fin k) (i : Fin (48 + K)) (hi : i.val < 48) :
    obank hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

/-- The shared bank is injective. -/
theorem obank_injective {K k : ℕ} (hk : k ≤ K) : (obank hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

/-- The input roles of `OrderW` are distinct registers. -/
theorem oroles (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (oS (CM := CM) (CQ := CQ)) ≠ oN ∧ (oS (CM := CM) (CQ := CQ)) ≠ oB ∧
      (oS (CM := CM) (CQ := CQ)) ≠ oH ∧ (oS (CM := CM) (CQ := CQ)) ≠ oF ∧
      (oN (CM := CM) (CQ := CQ)) ≠ oB ∧ (oN (CM := CM) (CQ := CQ)) ≠ oH ∧
      (oN (CM := CM) (CQ := CQ)) ≠ oF ∧ (oB (CM := CM) (CQ := CQ)) ≠ oH ∧
      (oB (CM := CM) (CQ := CQ)) ≠ oF ∧ (oH (CM := CM) (CQ := CQ)) ≠ oF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [obank] at h

/-- The input roles of the [LST26] code are distinct registers. -/
theorem rroles (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (rG (CM := CM) (CQ := CQ)) ≠ rK ∧ (rG (CM := CM) (CQ := CQ)) ≠ rB ∧
      (rG (CM := CM) (CQ := CQ)) ≠ rH ∧ (rG (CM := CM) (CQ := CQ)) ≠ rF ∧
      (rK (CM := CM) (CQ := CQ)) ≠ rB ∧ (rK (CM := CM) (CQ := CQ)) ≠ rH ∧
      (rK (CM := CM) (CQ := CQ)) ≠ rF ∧ (rB (CM := CM) (CQ := CQ)) ≠ rH ∧
      (rB (CM := CM) (CQ := CQ)) ≠ rF ∧ (rH (CM := CM) (CQ := CQ)) ≠ rF := by
  have hnd := CQ.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
  have inj := obank_injective (leQ CM CQ)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-! #### The degree from [LST26] -/

/-- **The state after the call of [LST26]** from `x` (frontier `f`): the own registers other than
`one`, `zero`, `seven`, `tmp`, `tdeg`, `frontier` are unchanged; the constants are set; `tdeg`
holds the degree `t = (OQ.run X gR).1`; the frontier is in `[f, f + T]`; memory below `f` is
unchanged. -/
structure RepPost (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ) {N : ℕ}
    (X gR : List (Equiv.Perm (Fin N))) (f : ℕ) (x y : Data (48 + bkA CM CQ)) : Prop where
  keep : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ one → i ≠ zero → i ≠ seven → i ≠ tmp →
    i ≠ tdeg → i ≠ frontier → y.regs i = x.regs i
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  seven_eq : y.regs seven = 7
  tdeg_eq : y.regs tdeg = (OQ.run X gR).1
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + citedPolyBound CQ.c (permListsSize [X, gR])
  mem_eq : ∀ c < f, y.mem c = x.mem c

/-- **The call of [LST26]** (`SimpleQuotientRepCode`); only the degree is read, at once. -/
theorem repPart_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (48 + bkA CM CQ)) {N f : ℕ} {X gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hX : PermListAt w x.mem (x.regs pX) X f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (h7 : Fits w 7) (hfit : Fits w (f + citedPolyBound CQ.c (permListsSize [X, gR]))) :
    ∃ y, ExecWithin w (repPart CM CQ) x y (citedPolyBound CQ.c (permListsSize [X, gR]) + 20) ∧
      RepPost CM CQ w X gR f x y := by
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs pR = p := ⟨_, rfl⟩
  rw [hPX] at hX
  rw [hPR] at hR
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := rroles CM CQ
  have h1 : Fits w 1 := h7.of_le (by omega)
  unfold repPart
  wram_exec [hPX, hPR, hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (CQ.exec (y₁.comap obankQ) (N := N) (f := f) (gG := X) (gK := gR) hw
      (by show y₁.regs rB = radix w; subst hy₁; wram_simp)
      (by show y₁.regs rH = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs rF = f; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs rG) X f; rw [em₁]; subst hy₁; wram_simp; exact hX)
      (by show PermListAt w y₁.mem (y₁.regs rK) gR f; rw [em₁]; subst hy₁; wram_simp; exact hR)
      hfit)
    renamed (obank_injective _) with y₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  obtain ⟨P2, hP2⟩ : ∃ p, y₂.regs rRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rF = F' := ⟨_, rfl⟩
  have hout₂' : DegPermListAt w y₂.mem P2 (OQ.run X gR) F₂ := by
    rw [← hP2, ← hF₂]; exact hout₂
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + citedPolyBound CQ.c (permListsSize [X, gR]) := by
    rw [← hF₂]; exact hhi₂
  have ht : y₂.mem P2 = (OQ.run X gR).1 := hout₂'.2.1
  have k₂ : ∀ i : Fin (48 + bkA CM CQ), i.val < 48 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => obank_ne _ j i hi
  wram_exec [hP2, ht, hF₂]
  refine ⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₂ i (by omega)]
    subst hy₁
    wram_simp
  · wram_simp
    rw [k₂ one (by simp)]
    subst hy₁
    wram_simp
  · wram_simp
    rw [k₂ zero (by simp)]
    subst hy₁
    wram_simp
  · wram_simp
    rw [k₂ seven (by simp)]
    subst hy₁
    wram_simp
  · wram_simp
  · wram_simp
    exact hlo₂'
  · wram_simp
    exact hhi₂'
  · wram_simp
    rw [hmem₂ c hc, em₁]

/-! #### The orders -/

/-- **The state after an order** (of `S`, frontier `F`, result in `dst`): the own registers
other than `dst` and `frontier` are unchanged; the order is a block at `dst`, above `F`, ending
below the frontier, which advanced by at most `OrderW.alloc`; memory below `F` is unchanged. -/
structure OrdPost (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (F : ℕ) (dst : Fin (48 + bkA CM CQ))
    (y z : Data (48 + bkA CM CQ)) : Prop where
  keep : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ dst → i ≠ frontier → z.regs i = y.regs i
  acc : Holds w z.mem (z.regs dst) (PermGroup.order OM S)
  acc_lo : F ≤ z.regs dst
  acc_end : blockEnd w (z.regs dst) (PermGroup.order OM S) ≤ z.regs frontier
  hi : z.regs frontier ≤ F + OrderW.alloc CM N S.length
  mem_eq : ∀ c < F, z.mem c = y.mem c

/-- **`order X`** (`OrderW` in the shared bank). -/
theorem ordX_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (48 + bkA CM CQ)) {N F : ℕ} {X : List (Equiv.Perm (Fin N))}
    (hF : y.regs frontier = F) (hn : y.regs nn = N) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hX : PermListAt w y.mem (y.regs pX) X F)
    (hfit : Fits w (F + OrderW.alloc CM N X.length)) :
    ∃ z, ExecWithin w (ordX CM CQ) y z (OrderW.time CM N X.length + 8) ∧
      OrdPost CM CQ w X F pA y z := by
  obtain ⟨PX, hPX⟩ : ∃ p, y.regs pX = p := ⟨_, rfl⟩
  rw [hPX] at hX
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := oroles CM CQ
  unfold ordX
  wram_exec [hPX, hn, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (OrderW.exec CM hw (y₁.comap obankO) (N := N) (f := F) (S := X)
      (by show y₁.regs oF = F; subst hy₁; wram_simp)
      (by show y₁.regs oN = N; subst hy₁; wram_simp)
      (by show y₁.regs oB = radix w; subst hy₁; wram_simp)
      (by show y₁.regs oH = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs oS) X F; rw [em₁]; subst hy₁; wram_simp; exact hX)
      hfit)
    renamed (obank_injective _) with y₂ ⟨⟨hhold₂, hlo₂, hend₂, hhi₂, hmem₂, -, -, -, -⟩, hframe₂⟩
  obtain ⟨A2, hA2⟩ : ∃ p, y₂.regs oRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs oF = F' := ⟨_, rfl⟩
  have hhold₂' : Holds w y₂.mem A2 (PermGroup.order OM X) := by rw [← hA2]; exact hhold₂
  have hlo₂' : F ≤ A2 := by rw [← hA2]; exact hlo₂
  have hend₂' : blockEnd w A2 (PermGroup.order OM X) ≤ F₂ := by
    rw [← hA2, ← hF₂]; exact hend₂
  have hhi₂' : F₂ ≤ F + OrderW.alloc CM N X.length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ i : Fin (48 + bkA CM CQ), i.val < 48 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => obank_ne _ j i hi
  wram_exec [hA2, hF₂]
  refine ⟨fun i hi h₁ h₂ => ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₂ i (by omega)]
    subst hy₁
    wram_simp
  · wram_simp
    exact hhold₂'
  · wram_simp
    exact hlo₂'
  · wram_simp
    exact hend₂'
  · wram_simp
    exact hhi₂'
  · wram_simp
    rw [hmem₂ c hc, em₁]

/-- **`order gR`** (`OrderW` in the shared bank). -/
theorem ordR_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (48 + bkA CM CQ)) {N F : ℕ} {gR : List (Equiv.Perm (Fin N))}
    (hF : y.regs frontier = F) (hn : y.regs nn = N) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hR : PermListAt w y.mem (y.regs pR) gR F)
    (hfit : Fits w (F + OrderW.alloc CM N gR.length)) :
    ∃ z, ExecWithin w (ordR CM CQ) y z (OrderW.time CM N gR.length + 8) ∧
      OrdPost CM CQ w gR F pB y z := by
  obtain ⟨PR, hPR⟩ : ∃ p, y.regs pR = p := ⟨_, rfl⟩
  rw [hPR] at hR
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := oroles CM CQ
  unfold ordR
  wram_exec [hPR, hn, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (OrderW.exec CM hw (y₁.comap obankO) (N := N) (f := F) (S := gR)
      (by show y₁.regs oF = F; subst hy₁; wram_simp)
      (by show y₁.regs oN = N; subst hy₁; wram_simp)
      (by show y₁.regs oB = radix w; subst hy₁; wram_simp)
      (by show y₁.regs oH = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs oS) gR F; rw [em₁]; subst hy₁; wram_simp; exact hR)
      hfit)
    renamed (obank_injective _) with y₂ ⟨⟨hhold₂, hlo₂, hend₂, hhi₂, hmem₂, -, -, -, -⟩, hframe₂⟩
  obtain ⟨A2, hA2⟩ : ∃ p, y₂.regs oRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs oF = F' := ⟨_, rfl⟩
  have hhold₂' : Holds w y₂.mem A2 (PermGroup.order OM gR) := by rw [← hA2]; exact hhold₂
  have hlo₂' : F ≤ A2 := by rw [← hA2]; exact hlo₂
  have hend₂' : blockEnd w A2 (PermGroup.order OM gR) ≤ F₂ := by
    rw [← hA2, ← hF₂]; exact hend₂
  have hhi₂' : F₂ ≤ F + OrderW.alloc CM N gR.length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ i : Fin (48 + bkA CM CQ), i.val < 48 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => obank_ne _ j i hi
  wram_exec [hA2, hF₂]
  refine ⟨fun i hi h₁ h₂ => ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₂ i (by omega)]
    subst hy₁
    wram_simp
  · wram_simp
    exact hhold₂'
  · wram_simp
    exact hlo₂'
  · wram_simp
    exact hend₂'
  · wram_simp
    exact hhi₂'
  · wram_simp
    rw [hmem₂ c hc, em₁]

/-! #### The quotient of the orders -/

/-- **The state after the division** (frontier `F`): the own registers other than `pQ` and
`frontier` are unchanged; `A / B` is a block at `pQ`, above `F`, ending below the frontier, which
advanced by at most `NatDivMod.alloc`; memory below `F` is unchanged. -/
structure DivPost {K : ℕ} (w : ℕ) (A B F : ℕ) (y z : Data (48 + K)) : Prop where
  keep : ∀ i : Fin (48 + K), i.val < 20 → i ≠ pQ → i ≠ frontier → z.regs i = y.regs i
  quo : Holds w z.mem (z.regs pQ) (A / B)
  quo_lo : F ≤ z.regs pQ
  quo_end : blockEnd w (z.regs pQ) (A / B) ≤ z.regs frontier
  hi : z.regs frontier ≤ F + NatDivMod.alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B)
  mem_eq : ∀ c < F, z.mem c = y.mem c

/-- **`A / B`** (`NatDivMod`). -/
theorem divPart_exec {K w : ℕ} (hw : 2 ≤ w) (y : Data (48 + K)) {A B F : ℕ}
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hA : Holds w y.mem (y.regs pA) A) (hAe : blockEnd w (y.regs pA) A ≤ F)
    (hB : Holds w y.mem (y.regs pB) B) (hBe : blockEnd w (y.regs pB) B ≤ F) (hB0 : 0 < B)
    (hfit : Fits w (F + NatDivMod.alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B))) :
    ∃ z, ExecWithin w divPart y z
        (NatDivMod.time (Nat.log 2 A + 1) (digitLen w A) (digitLen w B) + 10) ∧
      DivPost w A B F y z := by
  obtain ⟨PA, hPA⟩ : ∃ p, y.regs pA = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y.regs pB = p := ⟨_, rfl⟩
  rw [hPA] at hA hAe
  rw [hPB] at hB hBe
  unfold divPart
  wram_exec [hPA, hPB, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatDivMod.exec hw (y₁.comap dbank) (A := A) (B := B) (f := F)
      (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs dF = F; subst hy₁; wram_simp)
      (by show Holds w y₁.mem (y₁.regs dA) A; rw [em₁]; subst hy₁; wram_simp; exact hA)
      (by show blockEnd w (y₁.regs dA) A ≤ F; subst hy₁; wram_simp; exact hAe)
      (by show Holds w y₁.mem (y₁.regs dB) B; rw [em₁]; subst hy₁; wram_simp; exact hB)
      (by show blockEnd w (y₁.regs dB) B ≤ F; subst hy₁; wram_simp; exact hBe)
      hB0 hfit)
    renamed (xbank_injective _) with y₂
      ⟨⟨hlor, -, hendr, hquo, hendq, hhi₂, hmem₂, -, -, -, -⟩, hframe₂⟩
  obtain ⟨Q2, hQ2⟩ : ∃ p, y₂.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dF = F' := ⟨_, rfl⟩
  have hquo' : Holds w y₂.mem Q2 (A / B) := by rw [← hQ2]; exact hquo
  have hendq' : blockEnd w Q2 (A / B) ≤ F₂ := by rw [← hQ2, ← hF₂]; exact hendq
  have hhi₂' : F₂ ≤ F + NatDivMod.alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B) := by
    rw [← hF₂]; exact hhi₂
  have hloq : F ≤ Q2 := by
    have h := hendr
    rw [hQ2] at h
    unfold blockEnd at h
    omega
  have k₂ : ∀ i : Fin (48 + K), i.val < 20 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => xbank_ne _ j i (Or.inl hi)
  wram_exec [hQ2, hF₂]
  refine ⟨fun i hi h₁ h₂ => ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₂ i hi]
    subst hy₁
    wram_simp
  · wram_simp
    exact hquo'
  · wram_simp
    exact hloq
  · wram_simp
    exact hendq'
  · wram_simp
    exact hhi₂'
  · wram_simp
    rw [hmem₂ c hc, em₁]

/-! #### The factorial of the degree -/

/-- **The invariant of the factorial** after `j` of `t` steps, from the state `y₀` (frontier `F`):
the own registers other than `pF`, `kk`, `k1`, `tmp`, `frontier` are those of `y₀`; `j!` is a
block at `pF`, above `F`, ending below the frontier, which advanced by at most
`NatOfWord.alloc 1 + j · factIterAlloc t`; memory below `F` is unchanged. -/
structure FactInv {K : ℕ} (w : ℕ) (y₀ : Data (48 + K)) (t F : ℕ) (j : ℕ) (y : Data (48 + K)) :
    Prop where
  keep : ∀ i : Fin (48 + K), i.val < 20 → i ≠ pF → i ≠ kk → i ≠ k1 → i ≠ tmp →
    i ≠ frontier → y.regs i = y₀.regs i
  kk_eq : y.regs kk = j
  j_le : j ≤ t
  acc : Holds w y.mem (y.regs pF) j.factorial
  acc_lo : F ≤ y.regs pF
  acc_end : blockEnd w (y.regs pF) j.factorial ≤ y.regs frontier
  hi : y.regs frontier ≤ F + NatOfWord.alloc 1 + j * factIterAlloc t
  mem_eq : ∀ c < F, y.mem c = y₀.mem c

/-- **The start of the factorial**: `0! = 1` at the frontier. -/
theorem factInit_exec {K w : ℕ} (hw : 2 ≤ w) (y₀ : Data (48 + K)) {t F : ℕ}
    (hF : y₀.regs frontier = F) (hbeta : y₀.regs beta = radix w) (h1 : y₀.regs one = 1)
    (hfit : Fits w (F + NatOfWord.alloc 1)) :
    ∃ y, ExecWithin w factInit y₀ y (NatOfWord.time 1 + 8) ∧ FactInv w y₀ t F 0 y := by
  have hd1 : digitLen w 1 ≤ 1 := by
    have := digitLen_le_log hw 1
    rwa [Nat.log_one_right] at this
  have hf1 : Fits w 1 := hfit.of_le (by unfold NatOfWord.alloc; omega)
  have hfW : Fits w (F + NatOfWord.alloc (digitLen w 1)) :=
    hfit.of_le (by unfold NatOfWord.alloc; omega)
  unfold factInit
  wram_exec [h1, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y₀.mem := by subst hy₁; rfl
  have hv₁ : y₁.regs wVv = 1 := by subst hy₁; wram_simp
  wram_call (NatOfWord.exec hw (y₁.comap wbank) (f := F)
      (by show y₁.regs wBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs wFr = F; subst hy₁; wram_simp)
      (by show Fits w (y₁.regs wVv); rw [hv₁]; exact hf1)
      (by show Fits w (F + NatOfWord.alloc (digitLen w (y₁.regs wVv))); rw [hv₁]; exact hfW))
    renamed (xbank_injective _) with y₂ ⟨⟨hres₂, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs wFr = F' := ⟨_, rfl⟩
  have hv₁' : y₁.regs (wbank NatOfWord.vv) = 1 := hv₁
  rw [hv₁'] at hhold₂ hend₂ hhi₂
  rw [hF₂] at hend₂ hhi₂
  have hend₂' : F + 1 + digitLen w 1 ≤ F₂ := hend₂
  have k₂ : ∀ i : Fin (48 + K), i.val < 20 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => xbank_ne _ j i (Or.inl hi)
  have hWT : NatOfWord.time (digitLen w 1) ≤ NatOfWord.time 1 := by
    unfold NatOfWord.time; omega
  wram_exec [hres₂, hF₂]
  refine ⟨by rw [hv₁']; omega, fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp, Nat.zero_le _, ?_, ?_,
    ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₂ i hi]
    subst hy₁
    wram_simp
  · wram_simp
    rw [Nat.factorial_zero]
    exact hhold₂
  · wram_simp
    exact le_rfl
  · wram_simp
    rw [Nat.factorial_zero]
    exact hend₂
  · wram_simp
    rw [Nat.zero_mul, Nat.add_zero]
    unfold NatOfWord.alloc at hhi₂ ⊢
    omega
  · wram_simp
    rw [hmem₂ c hc, em₁]

/-- **One step of the factorial**: `(j + 1)! = j! · (j + 1)` (`NatOfWord`, `NatMul`). -/
theorem factBody_exec {K w : ℕ} (hw : 2 ≤ w) {y₀ : Data (48 + K)} {t F : ℕ}
    (hbeta : y₀.regs beta = radix w) (h1 : y₀.regs one = 1) (htf : Fits w t)
    (hft : Fits w (F + NatOfWord.alloc 1 + t * factIterAlloc t)) {j : ℕ} (y : Data (48 + K))
    (hy : FactInv w y₀ t F j y) (hj : j < t) :
    ∃ z, ExecWithin w factBody y z (factIterTime t) ∧ FactInv w y₀ t F (j + 1) z ∧
      z.regs kk = j + 1 := by
  obtain ⟨Fy, hFy⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ p, y.regs pF = p := ⟨_, rfl⟩
  have hacc := hy.acc
  rw [hP0] at hacc
  have hend := hy.acc_end
  rw [hP0, hFy] at hend
  have hend' : P0 + 1 + digitLen w j.factorial ≤ Fy := hend
  have hlo := hy.acc_lo
  rw [hP0] at hlo
  have hhi := hy.hi
  rw [hFy] at hhi
  have hkk := hy.kk_eq
  have ybeta : y.regs beta = radix w := (hy.keep beta (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)).trans hbeta
  have yone : y.regs one = 1 := (hy.keep one (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)).trans h1
  have hlj := digitLen_factorial_le hw (show j ≤ t by omega)
  have hfj1 : Fits w (j + 1) := htf.of_le (by omega)
  have hl1 := digitLen_le_three hw hfj1
  have hIA : (j + 1) * factIterAlloc t ≤ t * factIterAlloc t := Nat.mul_le_mul_right _ hj
  have hIA' : (j + 1) * factIterAlloc t = j * factIterAlloc t + factIterAlloc t :=
    Nat.succ_mul _ _
  have hWA : NatOfWord.alloc (digitLen w (j + 1)) ≤ NatOfWord.alloc 3 := by
    unfold NatOfWord.alloc; omega
  have hMA : NatMul.alloc (digitLen w j.factorial) (digitLen w (j + 1)) ≤
      NatMul.alloc (t * t + 1) 3 := by unfold NatMul.alloc; omega
  have hFA : factIterAlloc t = NatOfWord.alloc 3 + NatMul.alloc (t * t + 1) 3 := rfl
  have hfW : Fits w (Fy + NatOfWord.alloc (digitLen w (j + 1))) := hft.of_le (by omega)
  unfold factBody
  wram_exec [hkk, yone, ybeta, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hv₁ : y₁.regs wVv = j + 1 := by subst hy₁; wram_simp
  wram_call (NatOfWord.exec hw (y₁.comap wbank) (f := Fy)
      (by show y₁.regs wBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs wFr = Fy; subst hy₁; wram_simp)
      (by show Fits w (y₁.regs wVv); rw [hv₁]; exact hfj1)
      (by show Fits w (Fy + NatOfWord.alloc (digitLen w (y₁.regs wVv))); rw [hv₁]; exact hfW))
    renamed (xbank_injective _) with y₂ ⟨⟨hres₂, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs wFr = F' := ⟨_, rfl⟩
  have hv₁' : y₁.regs (wbank NatOfWord.vv) = j + 1 := hv₁
  rw [hv₁'] at hhold₂ hend₂ hhi₂
  rw [hF₂] at hend₂ hhi₂
  have hend₂' : Fy + 1 + digitLen w (j + 1) ≤ F₂ := hend₂
  have k₂ : ∀ i : Fin (48 + K), i.val < 20 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => xbank_ne _ j i (Or.inl hi)
  have y₂F : y₂.regs pF = P0 := by rw [k₂ pF (by simp)]; subst hy₁; wram_simp [hP0]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [ybeta]
  have hA₂ : Holds w y₂.mem P0 j.factorial := hacc.of_eqOn fun c _ hc => by
    rw [hmem₂ c (by unfold blockEnd at hc; omega), em₁]
  have hAe₂ : blockEnd w P0 j.factorial ≤ F₂ := by
    show P0 + 1 + digitLen w j.factorial ≤ F₂
    omega
  have hfM : Fits w (F₂ + NatMul.alloc (digitLen w j.factorial) (digitLen w (j + 1))) :=
    hft.of_le (by omega)
  wram_exec [hres₂, hF₂, y₂F, y₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NatMul.exec hw (y₃.comap mbank) (A := j.factorial) (B := j + 1) (f := F₂)
      (by show y₃.regs mBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs mFr = F₂; subst hy₃; wram_simp)
      (by show Holds w y₃.mem (y₃.regs mPa) j.factorial; rw [em₃]; subst hy₃; wram_simp; exact hA₂)
      (by show blockEnd w (y₃.regs mPa) j.factorial ≤ F₂; subst hy₃; wram_simp; exact hAe₂)
      (by show Holds w y₃.mem (y₃.regs mPb) (j + 1); rw [em₃]; subst hy₃; wram_simp; exact hhold₂)
      (by show blockEnd w (y₃.regs mPb) (j + 1) ≤ F₂; subst hy₃; wram_simp; exact hend₂)
      hfM)
    renamed (xbank_injective _) with y₄ ⟨⟨hres₄, hhold₄, hend₄, hhi₄, hmem₄, -, -, -⟩, hframe₄⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₄.regs mFr = F' := ⟨_, rfl⟩
  rw [hF₅] at hend₄ hhi₄
  have hfac : j.factorial * (j + 1) = (j + 1).factorial := by
    rw [Nat.factorial_succ, Nat.mul_comm]
  rw [hfac] at hhold₄ hend₄
  have k₄ : ∀ i : Fin (48 + K), i.val < 20 → y₄.regs i = y₃.regs i :=
    fun i hi => hframe₄ i fun j => xbank_ne _ j i (Or.inl hi)
  have y₄kk : y₄.regs kk = j := by
    rw [k₄ kk (by simp)]
    subst hy₃
    wram_simp
    rw [k₂ kk (by simp)]
    subst hy₁
    wram_simp [hkk]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp)]
    subst hy₃
    wram_simp
    rw [k₂ one (by simp)]
    subst hy₁
    wram_simp [yone]
  have hWT : NatOfWord.time (digitLen w (j + 1)) ≤ NatOfWord.time 3 := by
    unfold NatOfWord.time; omega
  have hMT := OrderW.mul_time_mono (show digitLen w j.factorial ≤ t * t + 1 from hlj)
    (show digitLen w (j + 1) ≤ 3 from hl1)
  have hend₄' : F₂ + 1 + digitLen w (j + 1).factorial ≤ F₅ := hend₄
  wram_exec [hres₄, hF₅, y₄kk, y₄one]
  refine ⟨by rw [hv₁']; unfold factIterTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, ?_,
    by omega, ?_, ?_, ?_, ?_, fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₄ i hi]
    subst hy₃
    wram_simp
    rw [k₂ i hi]
    subst hy₁
    wram_simp
    exact hy.keep i hi h₁ h₂ h₃ h₄ h₅
  · wram_simp
  · wram_simp
    exact hhold₄
  · wram_simp
    omega
  · wram_simp
    exact hend₄
  · wram_simp
    omega
  · wram_simp
    rw [hmem₄ c (by omega), em₃, hmem₂ c (by omega), em₁]
    exact hy.mem_eq c hc

/-- **The factorial `t!`** of the degree `t` in `tdeg`, from the invariant after `0` steps. -/
theorem factLoop_exec {K w : ℕ} (hw : 2 ≤ w) {y₀ : Data (48 + K)} {t F : ℕ}
    (hbeta : y₀.regs beta = radix w) (h1 : y₀.regs one = 1) (ht : y₀.regs tdeg = t)
    (htf : Fits w t) (hft : Fits w (F + NatOfWord.alloc 1 + t * factIterAlloc t))
    (y : Data (48 + K)) (hy : FactInv w y₀ t F 0 y) :
    ∃ z, ExecWithin w factLoop y z (t * (factIterTime t + 2) + 2) ∧ FactInv w y₀ t F t z := by
  obtain ⟨z, hz, hI, -⟩ := ExecWithin.loop_count (index := kk) (limit := tdeg)
    (body := factBody) (N := t) (T := factIterTime t) (FactInv w y₀ t F)
    (fun y hy => (hy.keep tdeg (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans ht)
    (fun y hy hlt => factBody_exec hw hbeta h1 htf hft y hy hlt)
    (by rw [hy.kk_eq]; exact Nat.zero_le _) (by rw [hy.kk_eq]; exact hy)
  rw [hy.kk_eq, Nat.sub_zero] at hz
  exact ⟨z, hz, hI⟩

/-! #### Halving, comparison and the flag -/

/-- **The state after the comparison** (frontier `F`, quotient `Q` at `pQ`, `H = E / 2`): the own
registers other than `tmp`, `frontier`, `ord` are unchanged; `ord` compares `Q` with `H`; the
frontier advanced by at most `NatShr1.alloc`; memory below `F` is unchanged. -/
structure TailPost {K : ℕ} (w : ℕ) (Q E F : ℕ) (y z : Data (48 + K)) : Prop where
  keep : ∀ i : Fin (48 + K), i.val < 20 → i ≠ tmp → i ≠ frontier → i ≠ ord →
    z.regs i = y.regs i
  ord_eq : z.regs ord = if Q < E / 2 then 0 else if Q = E / 2 then 1 else 2
  lo : F ≤ z.regs frontier
  hi : z.regs frontier ≤ F + NatShr1.alloc (digitLen w E)
  mem_eq : ∀ c < F, z.mem c = y.mem c

/-- **`E / 2` and the comparison** (`NatShr1`, `NatCmp`). -/
theorem tailPart_exec {K w : ℕ} (hw : 2 ≤ w) (y : Data (48 + K)) {Q E F : ℕ}
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hE : Holds w y.mem (y.regs pF) E) (hEe : blockEnd w (y.regs pF) E ≤ F)
    (hQ : Holds w y.mem (y.regs pQ) Q) (hQe : blockEnd w (y.regs pQ) Q ≤ F)
    (hfit : Fits w (F + NatShr1.alloc (digitLen w E))) :
    ∃ z, ExecWithin w tailPart y z
        (NatShr1.time (digitLen w E) + NatCmp.time (digitLen w Q) (digitLen w (E / 2)) + 12) ∧
      TailPost w Q E F y z := by
  obtain ⟨PE, hPE⟩ : ∃ p, y.regs pF = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, y.regs pQ = p := ⟨_, rfl⟩
  rw [hPE] at hE hEe
  rw [hPQ] at hQ hQe
  unfold tailPart
  wram_exec [hPE, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatShr1.exec hw (y₁.comap hbank) (A := E) (f := F)
      (by show y₁.regs hBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs hFr = F; subst hy₁; wram_simp)
      (by show Holds w y₁.mem (y₁.regs hA) E; rw [em₁]; subst hy₁; wram_simp; exact hE)
      (by show blockEnd w (y₁.regs hA) E ≤ F; subst hy₁; wram_simp; exact hEe)
      hfit)
    renamed (xbank_injective _) with y₂ ⟨⟨hres₂, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs hFr = F' := ⟨_, rfl⟩
  rw [hF₂] at hend₂ hhi₂
  have k₂ : ∀ i : Fin (48 + K), i.val < 20 → y₂.regs i = y₁.regs i :=
    fun i hi => hframe₂ i fun j => xbank_ne _ j i (Or.inl hi)
  have y₂Q : y₂.regs pQ = PQ := by rw [k₂ pQ (by simp)]; subst hy₁; wram_simp [hPQ]
  have hQ₂ : Holds w y₂.mem PQ Q := hQ.of_eqOn fun c _ hc => by
    rw [hmem₂ c (by omega), em₁]
  have hend₂' : F + 1 + digitLen w (E / 2) ≤ F₂ := hend₂
  have hfQ : Fits w (blockEnd w PQ Q) := hfit.of_le (by unfold NatShr1.alloc; omega)
  have hfH : Fits w (blockEnd w F (E / 2)) := hfit.of_le (by
    show F + 1 + digitLen w (E / 2) ≤ _
    omega)
  wram_exec [hres₂, hF₂, y₂Q]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NatCmp.exec hw (y₃.comap cbank) (A := Q) (B := E / 2)
      (by show Holds w y₃.mem (y₃.regs cA) Q; rw [em₃]; subst hy₃; wram_simp; exact hQ₂)
      (by show Holds w y₃.mem (y₃.regs cB) (E / 2); rw [em₃]; subst hy₃; wram_simp; exact hhold₂)
      (by show Fits w (blockEnd w (y₃.regs cA) Q); subst hy₃; wram_simp; exact hfQ)
      (by show Fits w (blockEnd w (y₃.regs cB) (E / 2)); subst hy₃; wram_simp; exact hfH))
    renamed (xbank_injective _) with y₄ ⟨⟨hord₄, hmem₄, -, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ i : Fin (48 + K), i.val < 20 → y₄.regs i = y₃.regs i :=
    fun i hi => hframe₄ i fun j => xbank_ne _ j i (Or.inl hi)
  wram_exec [hord₄]
  refine ⟨fun i hi h₁ h₂ h₃ => ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₄ i hi]
    subst hy₃
    wram_simp
    rw [k₂ i hi]
    subst hy₁
    wram_simp
  · wram_simp
  · wram_simp
    rw [k₄ frontier (by simp)]
    subst hy₃
    wram_simp
    omega
  · wram_simp
    rw [k₄ frontier (by simp)]
    subst hy₃
    wram_simp
    exact hhi₂
  · wram_simp
    rw [hmem₄, em₃, hmem₂ c hc, em₁]

/-- **The flag**: `0` if `t < 7`, and otherwise `1` iff `ord = 1`. -/
theorem flagCode_exec {K w : ℕ} (y : Data (48 + K)) {t o : ℕ} (ht : y.regs tdeg = t)
    (h7 : y.regs seven = 7) (ho : y.regs ord = o) (h1 : y.regs one = 1) (h0 : y.regs zero = 0) :
    ∃ z, ExecWithin w flagCode y z 5 ∧
      z = y.set flag (if t < 7 then 0 else if o = 1 then 1 else 0) := by
  unfold flagCode
  by_cases ht7 : t < 7
  · wram_exec [ht, h7, h0, ht7]
    rw [ite_eq_left ht7]
  · by_cases ho1 : o = 1
    · wram_exec [ht, h7, ho, h1, ho1]
      rw [ite_eq_right ht7, ite_eq_left ho1]
    · wram_exec [ht, h7, ho, h1, h0]
      rw [ite_eq_right ht7, ite_eq_right ho1]

/-! #### The test -/

/-- `NatDivMod.time` is monotone. -/
theorem div_time_mono {n n' a a' b b' : ℕ} (hn : n ≤ n') (ha : a ≤ a') (hb : b ≤ b') :
    NatDivMod.time n a b ≤ NatDivMod.time n' a' b' := by
  unfold NatDivMod.time
  gcongr

/-- `NatDivMod.alloc` is monotone. -/
theorem div_alloc_mono {n n' a a' b b' : ℕ} (hn : n ≤ n') (ha : a ≤ a') (hb : b ≤ b') :
    NatDivMod.alloc n a b ≤ NatDivMod.alloc n' a' b' := by
  unfold NatDivMod.alloc
  gcongr

/-- `factIterTime` is monotone. -/
theorem factIterTime_mono {t t' : ℕ} (h : t ≤ t') : factIterTime t ≤ factIterTime t' := by
  unfold factIterTime
  have := OrderW.mul_time_mono (Nat.add_le_add_right (Nat.mul_le_mul h h) 1) (le_refl 3)
  omega

/-- `factIterAlloc` is monotone. -/
theorem factIterAlloc_mono {t t' : ℕ} (h : t ≤ t') : factIterAlloc t ≤ factIterAlloc t' := by
  unfold factIterAlloc NatMul.alloc
  have := Nat.mul_le_mul h h
  omega

/-- A comparison result is `1` iff the numbers are equal. -/
theorem cmp_eq_one_iff (Q H : ℕ) :
    (if Q < H then 0 else if Q = H then 1 else 2) = 1 ↔ Q = H := by
  constructor
  · intro h
    split_ifs at h with h1 h2 <;> omega
  · intro h
    subst h
    simp

/-- **The test of Lemma 10 for alternating factors** (refines `isAltTest` exactly). With the
word size `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, generators `X` and `gR` of degree `N`
at `pX` and `pR` (`PermListAt`) below the frontier `f`, `N` in `nn`, the membership code `CM`
and the [LST26] code `CQ`, and `f + alloc CM CQ N |X| |gR|` fitting a word, the program computes
the degree `t = (OQ.run X gR).1` ([LST26], read at once), `order X` and `order gR` (`OrderW`),
their quotient (`NatDivMod`), `t!` (a loop of `NatOfWord` and `NatMul`), `t! / 2` (`NatShr1`) and
the comparison (`NatCmp`), and sets `flag` to `(isAltTest OM OQ X gR).toNat`, within
`time CM CQ N |X| |gR|` instructions; the frontier ends in `[f, f + alloc CM CQ N |X| |gR|]`;
memory below `f` and the registers `pX`, `pR`, `nn`, `beta`, `half` are unchanged. No reserved
cell is written after an oracle call: every output is allocated at the frontier after the calls
that precede it, and the output of [LST26] is used only through its degree cell, read
immediately. -/
theorem exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (48 + bkA CM CQ)) {N f : ℕ} {X gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hX : PermListAt w x.mem (x.regs pX) X f)
    (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + alloc CM CQ N X.length gR.length)) :
    ∃ y, ExecWithin w (program CM CQ) x y (time CM CQ N X.length gR.length) ∧
      y.regs flag = (isAltTest OM OQ X gR).toNat ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc CM CQ N X.length gR.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pX = x.regs pX ∧ y.regs pR = x.regs pR ∧ y.regs nn = N ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hps : permListsSize [X, gR] = N + X.length + gR.length :=
    SocleFactorsW.permListsSize_pair X gR
  obtain ⟨T, hT⟩ : ∃ T, citedPolyBound CQ.c (N + X.length + gR.length) = T := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t, (OQ.run X gR).1 = t := ⟨_, rfl⟩
  have htT : t ≤ T := by
    have := CQ.run_size X gR
    rw [hps, hT] at this
    rw [← htdef]
    omega
  have hal : alloc CM CQ N X.length gR.length = T + OrderW.alloc CM N X.length +
      OrderW.alloc CM N gR.length + NatDivMod.alloc (N * N + 1) (N * N + 1) (N * N + 1) +
      NatOfWord.alloc 1 + T * factIterAlloc T + NatShr1.alloc (T * T + 1) := by
    unfold alloc; rw [hT]
  have hOA1 : 4 ≤ OrderW.alloc CM N X.length := by
    unfold OrderW.alloc PruneW.alloc NatOfWord.alloc; omega
  have hOA2 : 4 ≤ OrderW.alloc CM N gR.length := by
    unfold OrderW.alloc PruneW.alloc NatOfWord.alloc; omega
  have hFA := factIterAlloc_mono htT
  have hFA' : t * factIterAlloc t ≤ T * factIterAlloc T := Nat.mul_le_mul htT hFA
  have h7 : Fits w 7 := hfit.of_le (by omega)
  -- the degree
  obtain ⟨y₁, hy₁, hp₁⟩ := repPart_exec CM CQ hw x hf hbeta hhalf hX hR h7
    (hfit.of_le (by rw [hps, hT]; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  have hlo₁ := hp₁.lo
  have hhi₁ := hp₁.hi
  rw [hF₁] at hlo₁ hhi₁
  rw [hps, hT] at hhi₁
  have k₁ : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ one → i ≠ zero → i ≠ seven →
      i ≠ tmp → i ≠ tdeg → i ≠ frontier → y₁.regs i = x.regs i := hp₁.keep
  have y₁X : PermListAt w y₁.mem (y₁.regs pX) X F₁ := by
    rw [k₁ pX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact (hX.mono_mem hp₁.mem_eq).mono hlo₁
  -- the order of `X`
  obtain ⟨y₂, hy₂, hp₂⟩ := ordX_exec CM CQ hw y₁ hF₁
    ((k₁ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hn)
    ((k₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta)
    ((k₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf)
    y₁X (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  have hhi₂ := hp₂.hi
  have hend₂ := hp₂.acc_end
  have hlo₂ := hp₂.acc_lo
  rw [hF₂] at hhi₂ hend₂
  have hend₂' : y₂.regs pA + 1 + digitLen w (PermGroup.order OM X) ≤ F₂ := hend₂
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [hp₂.mem_eq c (by omega), hp₁.mem_eq c hc]
  have k₂ : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ one → i ≠ zero → i ≠ seven →
      i ≠ tmp → i ≠ tdeg → i ≠ frontier → i ≠ pA → y₂.regs i = x.regs i :=
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ => (hp₂.keep i hi h₇ h₆).trans (k₁ i hi h₁ h₂ h₃ h₄ h₅ h₆)
  have y₂R : PermListAt w y₂.mem (y₂.regs pR) gR F₂ := by
    rw [k₂ pR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact (hR.mono_mem m₂).mono (by omega)
  -- the order of `gR`
  obtain ⟨y₃, hy₃, hp₃⟩ := ordR_exec CM CQ hw y₂ hF₂
    ((k₂ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hn)
    ((k₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hbeta)
    ((k₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hhalf)
    y₂R (hfit.of_le (by omega))
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  have hhi₃ := hp₃.hi
  have hend₃ := hp₃.acc_end
  have hlo₃ := hp₃.acc_lo
  rw [hF₃] at hhi₃ hend₃
  have hend₃' : y₃.regs pB + 1 + digitLen w (PermGroup.order OM gR) ≤ F₃ := hend₃
  have y₃A : y₃.regs pA = y₂.regs pA := hp₃.keep pA (by simp) (by simp) (by simp)
  have k₃ : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ one → i ≠ zero → i ≠ seven →
      i ≠ tmp → i ≠ tdeg → i ≠ frontier → i ≠ pA → i ≠ pB → y₃.regs i = x.regs i :=
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
      (hp₃.keep i hi h₈ h₆).trans (k₂ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  have hA₃ : Holds w y₃.mem (y₃.regs pA) (PermGroup.order OM X) := by
    rw [y₃A]
    exact hp₂.acc.of_eqOn fun c _ hc => hp₃.mem_eq c (by unfold blockEnd at hc; omega)
  -- the quotient
  have hlA := digitLen_permOrder_le hw OM X
  have hlB := digitLen_permOrder_le hw OM gR
  have hgA := log_permOrder_le OM X
  have hDA := div_alloc_mono (show Nat.log 2 (PermGroup.order OM X) + 1 ≤ N * N + 1 by omega)
    hlA hlB
  have hDT := div_time_mono (show Nat.log 2 (PermGroup.order OM X) + 1 ≤ N * N + 1 by omega)
    hlA hlB
  obtain ⟨y₄, hy₄, hp₄⟩ := divPart_exec hw y₃ (A := PermGroup.order OM X)
    (B := PermGroup.order OM gR) hF₃
    ((k₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hbeta)
    ((k₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hhalf)
    hA₃ (by rw [y₃A]; show y₂.regs pA + 1 + _ ≤ F₃; omega) hp₃.acc
    hend₃ (permOrder_pos OM gR) (hfit.of_le (by omega))
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  have hhi₄ := hp₄.hi
  have hend₄ := hp₄.quo_end
  have hlo₄ := hp₄.quo_lo
  rw [hF₄] at hhi₄ hend₄
  have hend₄' : y₄.regs pQ + 1 +
      digitLen w (PermGroup.order OM X / PermGroup.order OM gR) ≤ F₄ := hend₄
  have k₄ : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ one → i ≠ zero → i ≠ seven →
      i ≠ tmp → i ≠ tdeg → i ≠ frontier → i ≠ pA → i ≠ pB → i ≠ pQ → y₄.regs i = x.regs i :=
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
      (hp₄.keep i hi h₉ h₆).trans (k₃ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
  have r₄ : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ tmp → i ≠ frontier → i ≠ pA →
      i ≠ pB → i ≠ pQ → y₄.regs i = y₁.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ =>
    (hp₄.keep i hi h₅ h₂).trans ((hp₃.keep i hi h₄ h₂).trans (hp₂.keep i hi h₃ h₂))
  have y₄one : y₄.regs one = 1 :=
    (r₄ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hp₁.one_eq
  have y₄beta : y₄.regs beta = radix w :=
    (k₄ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hbeta
  have y₄t : y₄.regs tdeg = t :=
    (r₄ tdeg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (hp₁.tdeg_eq.trans htdef)
  -- the factorial
  have htf : Fits w t := hfit.of_le (by omega)
  obtain ⟨y₅, hy₅, hI₅⟩ := factInit_exec hw y₄ (t := t) hF₄ y₄beta y₄one
    (hfit.of_le (by omega))
  obtain ⟨y₆, hy₆, hI₆⟩ := factLoop_exec hw y₄beta y₄one y₄t htf (hfit.of_le (by omega)) y₅ hI₅
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  have hhi₆ := hI₆.hi
  have hend₆ := hI₆.acc_end
  have hlo₆ := hI₆.acc_lo
  rw [hF₆] at hhi₆ hend₆
  have hend₆' : y₆.regs pF + 1 + digitLen w t.factorial ≤ F₆ := hend₆
  have y₆Q : y₆.regs pQ = y₄.regs pQ :=
    hI₆.keep pQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hQ₆ : Holds w y₆.mem (y₆.regs pQ) (PermGroup.order OM X / PermGroup.order OM gR) := by
    rw [y₆Q]
    exact hp₄.quo.of_eqOn fun c _ hc => hI₆.mem_eq c (by unfold blockEnd at hc; omega)
  have hlE := digitLen_factorial_le hw (le_refl t)
  have hlET : digitLen w t.factorial ≤ T * T + 1 := by
    have := Nat.mul_le_mul htT htT
    omega
  have hSA : NatShr1.alloc (digitLen w t.factorial) ≤ NatShr1.alloc (T * T + 1) := by
    unfold NatShr1.alloc; omega
  -- halving and comparison
  obtain ⟨y₇, hy₇, hp₇⟩ := tailPart_exec hw y₆ (Q := PermGroup.order OM X / PermGroup.order OM gR)
    (E := t.factorial) hF₆
    ((hI₆.keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans y₄beta)
    hI₆.acc hend₆ hQ₆
    (by show y₆.regs pQ + 1 + _ ≤ F₆; rw [y₆Q]; omega) (hfit.of_le (by omega))
  have hhi₇ := hp₇.hi
  have hlo₇ := hp₇.lo
  have r₇ : ∀ i : Fin (48 + bkA CM CQ), i.val < 20 → i ≠ tmp → i ≠ frontier → i ≠ ord →
      i ≠ pF → i ≠ kk → i ≠ k1 → y₇.regs i = y₄.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ h₆ =>
    (hp₇.keep i hi h₁ h₂ h₃).trans (hI₆.keep i hi h₄ h₅ h₆ h₁ h₂)
  have y₇t : y₇.regs tdeg = t :=
    (r₇ tdeg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans y₄t
  have y₇seven : y₇.regs seven = 7 :=
    ((r₇ seven (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (r₄ seven (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))).trans hp₁.seven_eq
  have y₇one : y₇.regs one = 1 :=
    (r₇ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans y₄one
  have y₇zero : y₇.regs zero = 0 :=
    ((r₇ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (r₄ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))).trans hp₁.zero_eq
  obtain ⟨y₈, hy₈, rfl⟩ := flagCode_exec (w := w) y₇ y₇t y₇seven hp₇.ord_eq y₇one y₇zero
  -- costs
  have hFT := factIterTime_mono htT
  have hFT' : t * (factIterTime t + 2) ≤ T * (factIterTime T + 2) :=
    Nat.mul_le_mul htT (by omega)
  have hlQ : digitLen w (PermGroup.order OM X / PermGroup.order OM gR) ≤ N * N + 1 :=
    (digitLen_mono (Nat.div_le_self _ _)).trans hlA
  have hlH : digitLen w (t.factorial / 2) ≤ T * T + 1 :=
    (digitLen_mono (Nat.div_le_self _ _)).trans hlET
  have hST : NatShr1.time (digitLen w t.factorial) ≤ NatShr1.time (T * T + 1) := by
    unfold NatShr1.time; omega
  have hCT : NatCmp.time (digitLen w (PermGroup.order OM X / PermGroup.order OM gR))
      (digitLen w (t.factorial / 2)) ≤ NatCmp.time (N * N + 1) (T * T + 1) := by
    unfold NatCmp.time; omega
  have htime : time CM CQ N X.length gR.length = T + OrderW.time CM N X.length +
      OrderW.time CM N gR.length + NatDivMod.time (N * N + 1) (N * N + 1) (N * N + 1) +
      NatOfWord.time 1 + T * (factIterTime T + 2) + NatShr1.time (T * T + 1) +
      NatCmp.time (N * N + 1) (T * T + 1) + 100 := by
    unfold time; rw [hT]
  have hexec := hy₁.seq (hy₂.seq (hy₃.seq (hy₄.seq (hy₅.seq (hy₆.seq (hy₇.seq hy₈))))))
  have y₇X : y₇.regs pX = x.regs pX :=
    (r₇ pX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (k₄ pX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp))
  have y₇R : y₇.regs pR = x.regs pR :=
    (r₇ pR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (k₄ pR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp))
  have y₇N : y₇.regs nn = N :=
    ((r₇ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (k₄ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp))).trans hn
  have y₇beta : y₇.regs beta = radix w :=
    (r₇ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans y₄beta
  have y₇half : y₇.regs half = w / 2 :=
    ((r₇ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (k₄ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp))).trans hhalf
  refine ⟨_, hexec.mono ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htime, hps, hT]
    omega
  · rw [Data.set_regs_self, isAltTest_toNat, htdef]
    by_cases ht7 : t < 7
    · rw [ite_eq_left ht7, ite_eq_left ht7]
    · rw [ite_eq_right ht7, ite_eq_right ht7]
      by_cases hq : PermGroup.order OM X / PermGroup.order OM gR = t.factorial / 2
      · rw [ite_eq_left ((cmp_eq_one_iff _ _).2 hq), ite_eq_left hq]
      · rw [ite_eq_right (mt (cmp_eq_one_iff _ _).1 hq), ite_eq_right hq]
  · rw [Data.set_regs_of_ne (by simp)]
    omega
  · rw [Data.set_regs_of_ne (by simp), hal]
    omega
  · rw [Data.set_mem_apply, hp₇.mem_eq c (by omega), hI₆.mem_eq c (by omega),
      hp₄.mem_eq c (by omega), hp₃.mem_eq c (by omega), m₂ c hc]
  · rw [Data.set_regs_of_ne (by simp)]
    exact y₇X
  · rw [Data.set_regs_of_ne (by simp)]
    exact y₇R
  · rw [Data.set_regs_of_ne (by simp)]
    exact y₇N
  · rw [Data.set_regs_of_ne (by simp)]
    exact y₇beta
  · rw [Data.set_regs_of_ne (by simp)]
    exact y₇half

/-- **The test on renamed registers.** `IsAltTestW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r' w : ℕ}
    (g : Fin (48 + bkA CM CQ) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {X gR : List (Equiv.Perm (Fin N))} (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hX : PermListAt w x.mem (x.regs (g pX)) X f) (hR : PermListAt w x.mem (x.regs (g pR)) gR f)
    (hfit : Fits w (f + alloc CM CQ N X.length gR.length)) :
    ∃ y, ExecWithin w ((program CM CQ).rename g) x y (time CM CQ N X.length gR.length) ∧
      y.regs (g flag) = (isAltTest OM OQ X gR).toNat ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc CM CQ N X.length gR.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pX) = x.regs (g pX) ∧
      y.regs (g pR) = x.regs (g pR) ∧ y.regs (g nn) = N ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CM CQ hw (x.comap g) hf hn hbeta hhalf hX hR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- **The instruction bound in closed form**: polynomial in `N`, `|X| + |gR|`, the bound
`(CM.c (N + |X| + |gR| + N³ + 1))^CM.c` of the membership contract and the bound
`T = (CQ.c (N + |X| + |gR| + 1))^CQ.c` of [LST26] (cubic in `T`, from the factorial). -/
theorem time_le (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N sX sR : ℕ) :
    time CM CQ N sX sR ≤
      2 * (sX + sR + N ^ 4 + 1) *
          (citedPolyBound CM.c (N + sX + sR + N ^ 3) + 1000 * (N + 1) ^ 5) +
        400 * (N + 1) ^ 4 + 300 * (citedPolyBound CQ.c (N + sX + sR) + 1) ^ 3 := by
  have h1 := OrderW.time_le CM N sX
  have h2 := OrderW.time_le CM N sR
  have hB1 := membership_citedPolyBound_le CM.c
    (show N + sX + N ^ 3 ≤ N + sX + sR + N ^ 3 by omega)
  have hB2 := membership_citedPolyBound_le CM.c
    (show N + sR + N ^ 3 ≤ N + sX + sR + N ^ 3 by omega)
  generalize citedPolyBound CM.c (N + sX + sR + N ^ 3) = B at hB1 hB2 ⊢
  have e1 : OrderW.time CM N sX ≤ (sX + N ^ 4 + 1) * (B + 1000 * (N + 1) ^ 5) :=
    h1.trans (Nat.mul_le_mul_left _ (by omega))
  have e2 : OrderW.time CM N sR ≤ (sR + N ^ 4 + 1) * (B + 1000 * (N + 1) ^ 5) :=
    h2.trans (Nat.mul_le_mul_left _ (by omega))
  have e12 : (sX + N ^ 4 + 1) * (B + 1000 * (N + 1) ^ 5) +
      (sR + N ^ 4 + 1) * (B + 1000 * (N + 1) ^ 5) ≤
      2 * (sX + sR + N ^ 4 + 1) * (B + 1000 * (N + 1) ^ 5) := by
    have hle : (sX + N ^ 4 + 1) + (sR + N ^ 4 + 1) ≤ 2 * (sX + sR + N ^ 4 + 1) := by omega
    have := Nat.mul_le_mul_right (B + 1000 * (N + 1) ^ 5) hle
    rwa [Nat.add_mul] at this
  unfold time
  generalize citedPolyBound CQ.c (N + sX + sR) = T
  have key : NatDivMod.time (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.time 1 + T +
      T * (factIterTime T + 2) + NatShr1.time (T * T + 1) +
      NatCmp.time (N * N + 1) (T * T + 1) + 100 +
      (260 * N ^ 4 + 1600 * N ^ 3 + 1954 * N ^ 2 + 1600 * N + 244 * T ^ 3 + 883 * T ^ 2 +
        713 * T + 191) =
      400 * (N + 1) ^ 4 + 300 * (T + 1) ^ 3 := by
    unfold factIterTime NatDivMod.time NatOfWord.time NatMul.time NatShr1.time NatCmp.time
    ring
  omega

/-- **The cells in closed form**: polynomial in `N`, `|X| + |gR|`, the bound of the membership
contract and the bound `T` of [LST26]. -/
theorem alloc_le (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N sX sR : ℕ) :
    alloc CM CQ N sX sR ≤
      2 * (sX + sR + N + 1) * (citedPolyBound CM.c (N + sX + sR + N ^ 3) + 100 * (N + 1) ^ 5) +
        20 * (N + 1) ^ 4 + 20 * (citedPolyBound CQ.c (N + sX + sR) + 1) ^ 3 := by
  have h1 := OrderW.alloc_le CM N sX
  have h2 := OrderW.alloc_le CM N sR
  have hB1 := membership_citedPolyBound_le CM.c
    (show N + sX + N ^ 3 ≤ N + sX + sR + N ^ 3 by omega)
  have hB2 := membership_citedPolyBound_le CM.c
    (show N + sR + N ^ 3 ≤ N + sX + sR + N ^ 3 by omega)
  generalize citedPolyBound CM.c (N + sX + sR + N ^ 3) = B at hB1 hB2 ⊢
  have e1 : OrderW.alloc CM N sX ≤ (sX + N + 1) * (B + 100 * (N + 1) ^ 5) :=
    h1.trans (Nat.mul_le_mul_left _ (by omega))
  have e2 : OrderW.alloc CM N sR ≤ (sR + N + 1) * (B + 100 * (N + 1) ^ 5) :=
    h2.trans (Nat.mul_le_mul_left _ (by omega))
  have e12 : (sX + N + 1) * (B + 100 * (N + 1) ^ 5) + (sR + N + 1) * (B + 100 * (N + 1) ^ 5) ≤
      2 * (sX + sR + N + 1) * (B + 100 * (N + 1) ^ 5) := by
    have hle : (sX + N + 1) + (sR + N + 1) ≤ 2 * (sX + sR + N + 1) := by omega
    have := Nat.mul_le_mul_right (B + 100 * (N + 1) ^ 5) hle
    rwa [Nat.add_mul] at this
  unfold alloc
  generalize citedPolyBound CQ.c (N + sX + sR) = T
  have key : T + NatDivMod.alloc (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.alloc 1 +
      T * factIterAlloc T + NatShr1.alloc (T * T + 1) +
      (17 * N ^ 4 + 80 * N ^ 3 + 108 * N ^ 2 + 80 * N + 19 * T ^ 3 + 59 * T ^ 2 + 50 * T + 25) =
      20 * (N + 1) ^ 4 + 20 * (T + 1) ^ 3 := by
    unfold factIterAlloc NatDivMod.alloc NatOfWord.alloc NatMul.alloc NatShr1.alloc
    ring
  omega

end IsAltTestW

end SingleExponentialLIP.WordRAM
