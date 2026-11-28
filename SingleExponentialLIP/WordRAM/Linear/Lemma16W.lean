import SingleExponentialLIP.Algorithm.BalancedSplitF
import SingleExponentialLIP.WordRAM.Groups.Lemma10Exec

/-!
# Lemma 16 on the word RAM: the first-order state

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) is computed at Level F by
`Algorithm.BalancedSplitF.balancedSplitF` (`Algorithm/BalancedSplitF.lean`): Lemma 10, then the
loop `loopF` of halving steps `halvingStepF` (Lemma 14) on states `HState`. A state carries the
symbol action `sym : GL_d(ℤ) → Sym(Fin m)` as a *function*; the word RAM needs first-order data.
This file fixes that data and its representation in memory. No numbered statement of the paper is
proved here.

## The symbol action, first order

Starting from Lemma 10's action `ρ = Lemma10.rhoF …` (`rho0`), every state of the loop has the
action obtained from `ρ` by a chain of restrictions to the first half `Ω₁ = lowList m` (bit `true`)
or the second half `Ω₂ = highList m` (bit `false`) of the current symbols (`halfSym`, `symChain`):
`halvingStepF` and `homStepF` build their new states with `restrictSym (lowList m) … sym` and
`restrictSym (highList m) … sym` only. So a state is determined by the first-order data `HData`
(generators, the chain of bits, the equations of `T`), with `HData.toHState s₀ D` the Level-F
state. On the word RAM, `sym g` is computed by `RhoW` (Lemma 10's `ρ` on any matrix) followed by
one `RestrictPermW` per bit; this is exact on every matrix (no multiplicativity is used).

* `SymAct d`, `halfSym`, `symChain` (a left fold), `symChain_append_singleton`, `symChain_nil`.
* `HData`, `HData.toHState`; the new states of the halving step are `toHState` of the extended
  chains (`toHState_low`, `toHState_high`).
* `rho0`, `initData`; **`balancedSplitF_eq_loopF`**: `balancedSplitF` is `loopF` from
  `(initData …).toHState (rho0 …)` (by definition).

## Representation

* `chainWords bs` (`1` for `true`, `0` for `false`), `chainWords_append`.
* `RhoDataAt`: the inputs of `RhoW` besides the matrix (the socle factors `Ts`, the radical
  generators `gR`, the indices `I_B` and their number), all below `f`.
* `StateAt`: a state `D` in memory (the degree, the generators as `GLListAt` and with inverses,
  their symbol permutations `D.gens.map sym`, the chain, the equations as `VecListAt`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Algorithm Algorithm.BalancedSplitF

variable {d : ℕ}

/-! ### The symbol action as a chain of restrictions -/

/-- A symbol action together with its number of symbols. -/
abbrev SymAct (d : ℕ) : Type := Σ m : ℕ, GL (Fin d) ℤ → Equiv.Perm (Fin m)

/-- **One halving of the symbols**: the restriction of the action to the first half
`Ω₁ = lowList m` (`true`) or to the second half `Ω₂ = highList m` (`false`). -/
def halfSym (s : SymAct d) : Bool → SymAct d
  | true => ⟨(lowList s.1).length, restrictSym (lowList s.1) (nodup_lowList s.1) s.2⟩
  | false => ⟨(highList s.1).length, restrictSym (highList s.1) (nodup_highList s.1) s.2⟩

/-- **The action after a chain of halvings** (oldest bit first). -/
def symChain (s₀ : SymAct d) (bs : List Bool) : SymAct d :=
  bs.foldl halfSym s₀

/-- The empty chain. -/
@[simp] theorem symChain_nil (s₀ : SymAct d) : symChain s₀ [] = s₀ :=
  rfl

/-- One more halving. -/
theorem symChain_append_singleton (s₀ : SymAct d) (bs : List Bool) (b : Bool) :
    symChain s₀ (bs ++ [b]) = halfSym (symChain s₀ bs) b := by
  rw [symChain, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The prefix chains: one more bit. -/
theorem symChain_take_succ (s₀ : SymAct d) {bs : List Bool} {i : ℕ} (hi : i < bs.length) :
    symChain s₀ (bs.take (i + 1)) = halfSym (symChain s₀ (bs.take i)) bs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, symChain_append_singleton]

/-- The degree after a halving to `Ω₁`. -/
theorem halfSym_true_fst (s : SymAct d) : (halfSym s true).1 = s.1 / 2 :=
  length_lowList s.1

/-- The degree after a halving to `Ω₂`. -/
theorem halfSym_false_fst (s : SymAct d) : (halfSym s false).1 = s.1 - s.1 / 2 :=
  length_highList s.1

/-- A halving never increases the degree. -/
theorem halfSym_fst_le (s : SymAct d) (b : Bool) : (halfSym s b).1 ≤ s.1 := by
  cases b
  · rw [halfSym_false_fst]; omega
  · rw [halfSym_true_fst]; omega

/-- A chain never increases the degree. -/
theorem symChain_fst_le (s₀ : SymAct d) : ∀ bs : List Bool, (symChain s₀ bs).1 ≤ s₀.1 := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton bs b ih =>
    rw [symChain_append_singleton]
    exact (halfSym_fst_le _ b).trans ih

/-! ### First-order states -/

/-- **The first-order data of a state** of Lemma 16's loop: the generators of `Γ`, the chain of
halvings of the symbols (the action is `symChain s₀ bits`), and the equations of `T`. -/
structure HData (d : ℕ) where
  /-- Generators of `Γ`. -/
  gens : List (GL (Fin d) ℤ)
  /-- The chain of halvings of the symbols, oldest first. -/
  bits : List Bool
  /-- The equations of `T` (rows). -/
  eqs : List (Vec d)

/-- **The Level-F state of first-order data**, for the initial action `s₀`. -/
def HData.toHState (s₀ : SymAct d) (D : HData d) : HState d :=
  ⟨(symChain s₀ D.bits).1, D.gens, (symChain s₀ D.bits).2, D.eqs⟩

/-- The degree of a first-order state. -/
@[simp] theorem HData.toHState_m (s₀ : SymAct d) (D : HData d) :
    (D.toHState s₀).m = (symChain s₀ D.bits).1 :=
  rfl

/-- The generators of a first-order state. -/
@[simp] theorem HData.toHState_gens (s₀ : SymAct d) (D : HData d) :
    (D.toHState s₀).gens = D.gens :=
  rfl

/-- The equations of a first-order state. -/
@[simp] theorem HData.toHState_eqs (s₀ : SymAct d) (D : HData d) :
    (D.toHState s₀).eqs = D.eqs :=
  rfl

/-- **The new state on `Ω₁`** built by `homStepF` (first case) is first order: its action is
the chain extended by `true`. -/
theorem toHState_low (s₀ : SymAct d) (D : HData d) (g : List (GL (Fin d) ℤ)) (e : List (Vec d)) :
    (⟨(lowList (D.toHState s₀).m).length, g,
      restrictSym (lowList (D.toHState s₀).m) (nodup_lowList _) (D.toHState s₀).sym, e⟩ :
        HState d) = (⟨g, D.bits ++ [true], e⟩ : HData d).toHState s₀ := by
  show _ = (⟨(symChain s₀ (D.bits ++ [true])).1, g, (symChain s₀ (D.bits ++ [true])).2, e⟩ :
    HState d)
  rw [symChain_append_singleton]
  rfl

/-- **The new state on `Ω₂`** built by `homStepF` (second case) is first order: its action is
the chain extended by `false`. -/
theorem toHState_high (s₀ : SymAct d) (D : HData d) (g : List (GL (Fin d) ℤ)) (e : List (Vec d)) :
    (⟨(highList (D.toHState s₀).m).length, g,
      restrictSym (highList (D.toHState s₀).m) (nodup_highList _) (D.toHState s₀).sym, e⟩ :
        HState d) = (⟨g, D.bits ++ [false], e⟩ : HData d).toHState s₀ := by
  show _ = (⟨(symChain s₀ (D.bits ++ [false])).1, g, (symChain s₀ (D.bits ++ [false])).2, e⟩ :
    HState d)
  rw [symChain_append_singleton]
  rfl

/-! ### The initial state -/

section Init

variable (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
  (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle)

/-- **Lemma 10's action** `ρ` on `Ω = Fin (lemma10F … S).m`, the start of every chain. -/
def rho0 (S : List (GL (Fin d) ℤ)) : SymAct d :=
  ⟨(Lemma10.lemma10F M P16 O15 O11 O6 OL S).m, Lemma10.rhoF M P16 O15 O11 O6 OL S⟩

/-- **The initial first-order state**: Lemma 10's generators of `J`, the empty chain, no
equations (`T = E`). -/
def initData (S : List (GL (Fin d) ℤ)) : HData d :=
  ⟨(Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens, [], []⟩

/-- **`balancedSplitF` from first-order data** (by definition): the loop with fuel `m₀ + 1` from
the first-order initial state and Lemma 10's transversal. -/
theorem balancedSplitF_eq_loopF (FO : FactorOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) :
    balancedSplitF M P16 O15 O11 O6 OL FO Q S =
      loopF M FO ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1)
        ((initData M P16 O15 O11 O6 OL S).toHState (rho0 M P16 O15 O11 O6 OL S))
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T :=
  rfl

/-- The degree of Lemma 10's action. -/
@[simp] theorem rho0_fst (S : List (GL (Fin d) ℤ)) :
    (rho0 M P16 O15 O11 O6 OL S).1 = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m :=
  rfl

/-- The action of Lemma 10 on a matrix is `rhoF`. -/
@[simp] theorem rho0_snd (S : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) :
    (rho0 M P16 O15 O11 O6 OL S).2 g = Lemma10.rhoF M P16 O15 O11 O6 OL S g :=
  rfl

end Init

/-! ### Representation in memory -/

/-- **The chain of halvings as words**: `1` for `Ω₁` (`true`), `0` for `Ω₂` (`false`). -/
def chainWords (bs : List Bool) : List ℕ := bs.map fun b => if b then 1 else 0

/-- The length of the words of a chain. -/
@[simp] theorem length_chainWords (bs : List Bool) : (chainWords bs).length = bs.length :=
  List.length_map _

/-- The words of an extended chain. -/
theorem chainWords_append (bs bs' : List Bool) :
    chainWords (bs ++ bs') = chainWords bs ++ chainWords bs' :=
  List.map_append

/-- The word of a bit of a chain. -/
theorem getD_chainWords {bs : List Bool} {i : ℕ} (hi : i < bs.length) :
    (chainWords bs).getD i 0 = if bs[i] then 1 else 0 := by
  rw [chainWords, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi),
    List.getElem_map]

section Rep

variable (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
  (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle)

/-- **The data of Lemma 10's action `ρ` in memory** (the inputs of `RemoveRadicalW.RhoW` besides
the matrix): the socle factors `Ts = factorsF P16 O15 O11 O6 S` at `pT` (`PermListListAt`), the
radical generators `gR = radicalPerms P16 S` at `pR` (`PermListAt`), the indices `I_B` at `pB`
(`WordsAt`) and their number `nB`, all below `f`. -/
structure RhoDataAt (w : ℕ) (mem : ℕ → ℕ) (S : List (GL (Fin d) ℤ)) (pT pR pB nB f : ℕ) :
    Prop where
  /-- The socle factors. -/
  hTs : PermListListAt w mem pT (Lemma10.factorsF P16 O15 O11 O6 S) f
  /-- The radical generators. -/
  hR : PermListAt w mem pR (RadicalRemoval.radicalPerms P16 S) f
  /-- The indices `I_B`. -/
  hB : WordsAt mem pB ((Lemma10.ibIdx M OL (Lemma10.factorsF P16 O15 O11 O6 S)
    (RadicalRemoval.radicalPerms P16 S)).map Fin.val) f
  /-- The number of indices `I_B`. -/
  hnB : nB = (Lemma10.ibIdx M OL (Lemma10.factorsF P16 O15 O11 O6 S)
    (RadicalRemoval.radicalPerms P16 S)).length

variable {M P16 O15 O11 O6 OL}

/-- **Frame.** The data of `ρ` below `f` stays valid when memory below `f` is unchanged. -/
theorem RhoDataAt.mono_mem {w : ℕ} {mem mem' : ℕ → ℕ} {S : List (GL (Fin d) ℤ)}
    {pT pR pB nB f : ℕ} (h : RhoDataAt M P16 O15 O11 O6 OL w mem S pT pR pB nB f)
    (hm : ∀ a < f, mem' a = mem a) : RhoDataAt M P16 O15 O11 O6 OL w mem' S pT pR pB nB f := by
  obtain ⟨hTs, hR, hB, hnB⟩ := h
  refine ⟨?_, hR.mono_mem hm, ?_, hnB⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hTs
    refine ⟨h₁, by rw [hm _ (by omega), h₂], fun k hk => ?_⟩
    rw [hm _ (by omega)]
    exact (h₃ k hk).mono_mem hm
  · exact hB.mono_mem hm

/-- Raising the bound keeps the data of `ρ` valid. -/
theorem RhoDataAt.mono {w : ℕ} {mem : ℕ → ℕ} {S : List (GL (Fin d) ℤ)} {pT pR pB nB f f' : ℕ}
    (h : RhoDataAt M P16 O15 O11 O6 OL w mem S pT pR pB nB f) (hf : f ≤ f') :
    RhoDataAt M P16 O15 O11 O6 OL w mem S pT pR pB nB f' := by
  obtain ⟨hTs, hR, hB, hnB⟩ := h
  refine ⟨?_, hR.mono hf, hB.mono hf, hnB⟩
  obtain ⟨h₁, h₂, h₃⟩ := hTs
  exact ⟨by omega, h₂, fun k hk => (h₃ k hk).mono hf⟩

end Rep

/-- **A first-order state in memory**, for the initial action `s₀`: the degree `m` of the action
of the chain, the generators at `pgl` (`GLListAt`) and with their inverses at `pgp`
(`GLPairListAt`), their symbol permutations `D.gens.map sym` at `pperm` (`PermListAt`), the chain at
`pbits` (`WordsAt` of `chainWords`) with its length `nbits`, and the equations of `T` at `peqs`
(`VecListAt`, which records the dimension `d` even for no equations), all below `f`. -/
structure StateAt (w : ℕ) (mem : ℕ → ℕ) (s₀ : SymAct d) (D : HData d)
    (m pgl pgp pperm pbits nbits peqs f : ℕ) : Prop where
  /-- The degree. -/
  m_eq : m = (symChain s₀ D.bits).1
  /-- The generators. -/
  gl : GLListAt w mem pgl D.gens f
  /-- The generators with their inverses. -/
  gp : TupleTransporterW.GLPairListAt w mem pgp D.gens f
  /-- The symbol permutations of the generators. -/
  perm : PermListAt w mem pperm (D.gens.map (symChain s₀ D.bits).2) f
  /-- The chain. -/
  bits : WordsAt mem pbits (chainWords D.bits) f
  /-- The length of the chain. -/
  nbits_eq : nbits = D.bits.length
  /-- The equations of `T`. -/
  eqs : VecListAt w mem peqs D.eqs.get f

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem StateAt.mono_mem {w : ℕ} {mem mem' : ℕ → ℕ} {s₀ : SymAct d} {D : HData d}
    {m pgl pgp pperm pbits nbits peqs f : ℕ}
    (h : StateAt w mem s₀ D m pgl pgp pperm pbits nbits peqs f) (hm : ∀ a < f, mem' a = mem a) :
    StateAt w mem' s₀ D m pgl pgp pperm pbits nbits peqs f := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨h₁, h₂.mono_mem hm, h₃.mono_mem hm, h₄.mono_mem hm, h₅.mono_mem hm, h₆, h₇.mono_mem hm⟩

end SingleExponentialLIP.WordRAM.Lemma16W
