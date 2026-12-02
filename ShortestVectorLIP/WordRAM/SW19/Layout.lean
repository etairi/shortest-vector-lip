import ShortestVectorLIP.WordRAM.OracleContracts
import ShortestVectorLIP.Algorithm.SW19.Basic

/-!
# [SW19] on the word RAM: memory layouts (M9, W0)

Milestone M9 replaces the cited result [SW19] (canonical labeling of hereditarily finite objects,
`CanonLabelingOracle`) by an implementation of [SW19, Thm. 17]. The Level-F objects are in
`Algorithm/SW19/Basic.lean`: labeling cosets `LCoset N = Perm (Fin N) × List (Perm (Fin N))`
(`(ρ, S)` for `ρ⟨S⟩`), sets of vertices `Finset (Fin N)`, and the instances `HyperInst N` (CL_Hyper,
Lemma 12) and `SetInst N` (CL_Set, Lemma 15). This file fixes how they are stored in the memory of
the word RAM. It proves no numbered statement of [SW19] or of the paper.

## Layouts

All layouts follow the conventions of `docs/BIGNUM_BRIEF.md`: a predicate `At w m p x f` ("at width
`w`, the memory `m` holds `x` at `p`, using cells below `f`"), with the frame lemmas `mono_mem`
(memory below `f` unchanged) and `mono` (raising `f`), and `unique` (the memory determines the
value).

* `LCosetAt w m p C f`: a labeling coset `C = (ρ, S)` as the **coset node of `HFObjAt`**: the tag
  `1` at `p`, a pointer to `ρ` (`PermAt`) at `p + 1` and a pointer to `S` (`PermListAt`) at
  `p + 2` (`lcosetAt_iff_hfObjAt`: it is `HFObjAt w m p C.obj f`). So a coset can be used directly
  as an atom of an encoded object, and by the comparison routines of
  `WordRAM/Groups/CanonTransporter2.lean` (`ObjEqW.cosetEq`).
* `VSetAt w m p A f`: a set of vertices `A ⊆ Fin N` as a flag array: the cell `p` holds `N`, the
  cell `p + 1 + i` holds `1` if `i ∈ A` and `0` otherwise (the body of `FinsetAt`,
  `WordRAM/Linear/HalvingTools2.lean`, with the width argument of the other layouts).
* `LCosetListAt w m q l f`: a list of labeling cosets: the length at `q`, then a pointer to the
  coset `l[k]` (`LCosetAt`) at `q + 1 + k`.
* `HyperListAt w m q K f`: the hypergraph `K : List (LCoset N × Finset (Fin N))` of CL_Hyper: the
  length at `q`, then for entry `k` a pointer to the coset at `q + 1 + 2k` and a pointer to the
  vertex set at `q + 2 + 2k`.
* `HyperInstAt w m p x f`: an instance of CL_Hyper, the record `[→K, →A]`.
* `SetListAt w m q L f`: the list `L : List (LCoset N × LCoset N)` of CL_Set: the length at `q`,
  then for entry `k` pointers to the two cosets at `q + 1 + 2k` and `q + 2 + 2k`.
* `SetInstAt w m p x f`: an instance of CL_Set, the record `[→L, →A, →C]`.

Pointers may be shared (several entries may point to the same coset); the degree `N` is recorded
in every permutation and vertex set.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19

/-! ### Labeling cosets -/

/-- **A labeling coset** `C = (ρ, S)` at `p`: the coset node of `HFObjAt`, i.e. the tag `1` at
`p`, a pointer to the representative `ρ` (`PermAt`) at `p + 1` and a pointer to the generators `S`
(`PermListAt`) at `p + 2`, all below `f` (`lcosetAt_iff_hfObjAt`). -/
def LCosetAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {N : ℕ} (C : LCoset N) (f : ℕ) : Prop :=
  p + 2 < f ∧ m p = 1 ∧ PermAt w m (m (p + 1)) C.1 f ∧ PermListAt w m (m (p + 2)) C.2 f

section LCosetAt

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **A labeling coset in memory is its coset node** as an atom of a hereditarily finite object. -/
theorem lcosetAt_iff_hfObjAt {p f : ℕ} {C : LCoset N} :
    LCosetAt w m p C f ↔ HFObjAt w m p C.obj f := by
  constructor
  · rintro ⟨hp, htag, hρ, hS⟩
    exact .coset C.1 C.2 hp htag hρ hS
  · intro h
    cases h with
    | coset _ _ hp htag hρ hS => exact ⟨hp, htag, hρ, hS⟩

/-- **Frame.** A labeling coset below `f` stays valid when memory below `f` is unchanged. -/
theorem LCosetAt.mono_mem {p f : ℕ} {C : LCoset N} (h : LCosetAt w m p C f)
    (hm : ∀ a < f, m' a = m a) : LCosetAt w m' p C f := by
  obtain ⟨hp, htag, hρ, hS⟩ := h
  refine ⟨hp, by rw [hm p (by omega), htag], ?_, ?_⟩
  · rw [hm (p + 1) (by omega)]
    exact hρ.mono_mem hm
  · rw [hm (p + 2) hp]
    exact hS.mono_mem hm

/-- Raising the bound keeps a labeling coset valid. -/
theorem LCosetAt.mono {p f f' : ℕ} {C : LCoset N} (h : LCosetAt w m p C f) (hf : f ≤ f') :
    LCosetAt w m p C f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1.mono hf, h.2.2.2.mono hf⟩

/-- **The representation determines the labeling coset** (as a pair: representative and
generator list). -/
theorem LCosetAt.unique {p f f' : ℕ} {C C' : LCoset N} (h : LCosetAt w m p C f)
    (h' : LCosetAt w m p C' f') : C = C' :=
  Prod.ext (h.2.2.1.unique h'.2.2.1) (h.2.2.2.unique h'.2.2.2)

/-- The representative of a stored labeling coset. -/
theorem LCosetAt.rep {p f : ℕ} {C : LCoset N} (h : LCosetAt w m p C f) :
    PermAt w m (m (p + 1)) C.1 f :=
  h.2.2.1

/-- The generators of a stored labeling coset. -/
theorem LCosetAt.gens {p f : ℕ} {C : LCoset N} (h : LCosetAt w m p C f) :
    PermListAt w m (m (p + 2)) C.2 f :=
  h.2.2.2

/-- A coset node built from a stored representative and a stored generator list. -/
theorem LCosetAt.of_cells {p f : ℕ} {ρ : Equiv.Perm (Fin N)} {S : List (Equiv.Perm (Fin N))}
    (hp : p + 2 < f) (htag : m p = 1) (hρ : PermAt w m (m (p + 1)) ρ f)
    (hS : PermListAt w m (m (p + 2)) S f) : LCosetAt w m p (ρ, S) f :=
  ⟨hp, htag, hρ, hS⟩

end LCosetAt

/-! ### Sets of vertices -/

/-- **A set of vertices** `A ⊆ Fin N` at `p`: the cell `p` holds `N` and the cell `p + 1 + i` holds
the flag `1` if `i ∈ A` and `0` otherwise, all below `f` (the body of `FinsetAt` of
`WordRAM/Linear/HalvingTools2.lean`, with a width argument for uniformity). -/
def VSetAt (_w : ℕ) (m : ℕ → ℕ) (p : ℕ) {N : ℕ} (A : Finset (Fin N)) (f : ℕ) : Prop :=
  p + N < f ∧ m p = N ∧ ∀ i : Fin N, m (p + 1 + (i : ℕ)) = if i ∈ A then 1 else 0

section VSetAt

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- A set of vertices at `p` depends only on the cells in `[p, p + 1 + N)`. -/
theorem VSetAt.frame {p f : ℕ} {A : Finset (Fin N)} (h : VSetAt w m p A f)
    (hm : ∀ a, p ≤ a → a < p + 1 + N → m' a = m a) : VSetAt w m' p A f :=
  ⟨h.1, by rw [hm p le_rfl (by omega), h.2.1], fun i => by
    rw [hm _ (by omega) (by have := i.2; omega), h.2.2 i]⟩

/-- **Frame.** A set of vertices below `f` stays valid when memory below `f` is unchanged. -/
theorem VSetAt.mono_mem {p f : ℕ} {A : Finset (Fin N)} (h : VSetAt w m p A f)
    (hm : ∀ a < f, m' a = m a) : VSetAt w m' p A f :=
  h.frame fun a _ ha => hm a (by have := h.1; omega)

/-- Raising the bound keeps a set of vertices valid. -/
theorem VSetAt.mono {p f f' : ℕ} {A : Finset (Fin N)} (h : VSetAt w m p A f) (hf : f ≤ f') :
    VSetAt w m p A f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- **The representation determines the set.** -/
theorem VSetAt.unique {p f f' : ℕ} {A A' : Finset (Fin N)} (h : VSetAt w m p A f)
    (h' : VSetAt w m p A' f') : A = A' := by
  ext i
  have e := (h.2.2 i).symm.trans (h'.2.2 i)
  by_cases hi : i ∈ A <;> by_cases hi' : i ∈ A' <;> simp_all

/-- The length cell determines the degree. -/
theorem VSetAt.card_eq {p f f' N' : ℕ} {A : Finset (Fin N)} {A' : Finset (Fin N')}
    (h : VSetAt w m p A f) (h' : VSetAt w m p A' f') : N = N' :=
  h.2.1.symm.trans h'.2.1

/-- The flag of a vertex. -/
theorem VSetAt.flag {p f : ℕ} {A : Finset (Fin N)} (h : VSetAt w m p A f) (i : Fin N) :
    m (p + 1 + (i : ℕ)) = if i ∈ A then 1 else 0 :=
  h.2.2 i

/-- The flags are at most `1`. -/
theorem VSetAt.flag_le_one {p f : ℕ} {A : Finset (Fin N)} (h : VSetAt w m p A f) {j : ℕ}
    (hj : j < N) : m (p + 1 + j) ≤ 1 := by
  have e := h.2.2 ⟨j, hj⟩
  simp only at e
  rw [e]
  split_ifs <;> omega

end VSetAt

/-! ### Lists of labeling cosets -/

/-- **A list of labeling cosets** at `q`: the cell `q` holds the length and the cell `q + 1 + k` a
pointer to the coset `l[k]` (`LCosetAt`), all below `f`. -/
def LCosetListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (l : List (LCoset N)) (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), LCosetAt w m (m (q + 1 + k)) l[k] f

section LCosetListAt

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **Frame.** A list of labeling cosets below `f` stays valid when memory below `f` is
unchanged. -/
theorem LCosetListAt.mono_mem {q f : ℕ} {l : List (LCoset N)} (h : LCosetListAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : LCosetListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- Raising the bound keeps a list of labeling cosets valid. -/
theorem LCosetListAt.mono {q f f' : ℕ} {l : List (LCoset N)} (h : LCosetListAt w m q l f)
    (hf : f ≤ f') : LCosetListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **The representation determines the list.** -/
theorem LCosetListAt.unique {q f f' : ℕ} {l l' : List (LCoset N)} (h : LCosetListAt w m q l f)
    (h' : LCosetListAt w m q l' f') : l = l' := by
  have hlen : l.length = l'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem hlen fun k hk hk' => (h.2.2 k hk).unique (h'.2.2 k hk')

end LCosetListAt

/-! ### Instances of CL_Hyper -/

/-- **The hypergraph** `K = [(Δᵢρᵢ, Sᵢ)]` of a CL_Hyper instance at `q`: the cell `q` holds the
length; for entry `k`, the cell `q + 1 + 2k` holds a pointer to the coset (`LCosetAt`) and the cell
`q + 2 + 2k` a pointer to the vertex set (`VSetAt`), all below `f`. -/
def HyperListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (K : List (LCoset N × Finset (Fin N)))
    (f : ℕ) : Prop :=
  q + 1 + 2 * K.length ≤ f ∧ m q = K.length ∧
    ∀ k (hk : k < K.length), LCosetAt w m (m (q + 1 + 2 * k)) K[k].1 f ∧
      VSetAt w m (m (q + 2 + 2 * k)) K[k].2 f

/-- **A CL_Hyper instance** `x = (K, A)` at `p`: the record `[→K, →A]`, with `K` a `HyperListAt`
and the focus `A` a `VSetAt`, all below `f`. -/
def HyperInstAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {N : ℕ} (x : HyperInst N) (f : ℕ) : Prop :=
  p + 1 < f ∧ HyperListAt w m (m p) x.K f ∧ VSetAt w m (m (p + 1)) x.A f

section HyperAt

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **Frame.** A hypergraph below `f` stays valid when memory below `f` is unchanged. -/
theorem HyperListAt.mono_mem {q f : ℕ} {K : List (LCoset N × Finset (Fin N))}
    (h : HyperListAt w m q K f) (hm : ∀ a < f, m' a = m a) : HyperListAt w m' q K f := by
  obtain ⟨hq, hlen, hK⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + 2 * k) (by omega), hm (q + 2 + 2 * k) (by omega)]
  exact ⟨(hK k hk).1.mono_mem hm, (hK k hk).2.mono_mem hm⟩

/-- Raising the bound keeps a hypergraph valid. -/
theorem HyperListAt.mono {q f f' : ℕ} {K : List (LCoset N × Finset (Fin N))}
    (h : HyperListAt w m q K f) (hf : f ≤ f') : HyperListAt w m q K f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => ⟨(h.2.2 k hk).1.mono hf, (h.2.2 k hk).2.mono hf⟩⟩

/-- **The representation determines the hypergraph.** -/
theorem HyperListAt.unique {q f f' : ℕ} {K K' : List (LCoset N × Finset (Fin N))}
    (h : HyperListAt w m q K f) (h' : HyperListAt w m q K' f') : K = K' := by
  have hlen : K.length = K'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem hlen fun k hk hk' =>
    Prod.ext ((h.2.2 k hk).1.unique (h'.2.2 k hk').1) ((h.2.2 k hk).2.unique (h'.2.2 k hk').2)

/-- **Frame.** A CL_Hyper instance below `f` stays valid when memory below `f` is unchanged. -/
theorem HyperInstAt.mono_mem {p f : ℕ} {x : HyperInst N} (h : HyperInstAt w m p x f)
    (hm : ∀ a < f, m' a = m a) : HyperInstAt w m' p x f := by
  obtain ⟨hp, hK, hA⟩ := h
  refine ⟨hp, ?_, ?_⟩
  · rw [hm p (by omega)]
    exact hK.mono_mem hm
  · rw [hm (p + 1) hp]
    exact hA.mono_mem hm

/-- Raising the bound keeps a CL_Hyper instance valid. -/
theorem HyperInstAt.mono {p f f' : ℕ} {x : HyperInst N} (h : HyperInstAt w m p x f)
    (hf : f ≤ f') : HyperInstAt w m p x f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.mono hf⟩

/-- **The representation determines the CL_Hyper instance.** -/
theorem HyperInstAt.unique {p f f' : ℕ} {x x' : HyperInst N} (h : HyperInstAt w m p x f)
    (h' : HyperInstAt w m p x' f') : x = x' := by
  obtain ⟨K, A⟩ := x
  obtain ⟨K', A'⟩ := x'
  have e₁ : K = K' := h.2.1.unique h'.2.1
  have e₂ : A = A' := h.2.2.unique h'.2.2
  rw [e₁, e₂]

end HyperAt

/-! ### Instances of CL_Set -/

/-- **The list** `L = [(Δᵢρᵢ, Θᵢτᵢ)]` of a CL_Set instance at `q`: the cell `q` holds the length;
for entry `k`, the cells `q + 1 + 2k` and `q + 2 + 2k` hold pointers to the two cosets
(`LCosetAt`), all below `f`. -/
def SetListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (L : List (LCoset N × LCoset N)) (f : ℕ) :
    Prop :=
  q + 1 + 2 * L.length ≤ f ∧ m q = L.length ∧
    ∀ k (hk : k < L.length), LCosetAt w m (m (q + 1 + 2 * k)) L[k].1 f ∧
      LCosetAt w m (m (q + 2 + 2 * k)) L[k].2 f

/-- **A CL_Set instance** `x = (L, A, C)` at `p`: the record `[→L, →A, →C]`, with `L` a
`SetListAt` and the parameters `A`, `C` `VSetAt`s, all below `f`. -/
def SetInstAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {N : ℕ} (x : SetInst N) (f : ℕ) : Prop :=
  p + 2 < f ∧ SetListAt w m (m p) x.L f ∧ VSetAt w m (m (p + 1)) x.A f ∧
    VSetAt w m (m (p + 2)) x.C f

section SetAt

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **Frame.** A CL_Set list below `f` stays valid when memory below `f` is unchanged. -/
theorem SetListAt.mono_mem {q f : ℕ} {L : List (LCoset N × LCoset N)} (h : SetListAt w m q L f)
    (hm : ∀ a < f, m' a = m a) : SetListAt w m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + 2 * k) (by omega), hm (q + 2 + 2 * k) (by omega)]
  exact ⟨(hL k hk).1.mono_mem hm, (hL k hk).2.mono_mem hm⟩

/-- Raising the bound keeps a CL_Set list valid. -/
theorem SetListAt.mono {q f f' : ℕ} {L : List (LCoset N × LCoset N)} (h : SetListAt w m q L f)
    (hf : f ≤ f') : SetListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => ⟨(h.2.2 k hk).1.mono hf, (h.2.2 k hk).2.mono hf⟩⟩

/-- **The representation determines the CL_Set list.** -/
theorem SetListAt.unique {q f f' : ℕ} {L L' : List (LCoset N × LCoset N)}
    (h : SetListAt w m q L f) (h' : SetListAt w m q L' f') : L = L' := by
  have hlen : L.length = L'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem hlen fun k hk hk' =>
    Prod.ext ((h.2.2 k hk).1.unique (h'.2.2 k hk').1) ((h.2.2 k hk).2.unique (h'.2.2 k hk').2)

/-- **Frame.** A CL_Set instance below `f` stays valid when memory below `f` is unchanged. -/
theorem SetInstAt.mono_mem {p f : ℕ} {x : SetInst N} (h : SetInstAt w m p x f)
    (hm : ∀ a < f, m' a = m a) : SetInstAt w m' p x f := by
  obtain ⟨hp, hL, hA, hC⟩ := h
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [hm p (by omega)]
    exact hL.mono_mem hm
  · rw [hm (p + 1) (by omega)]
    exact hA.mono_mem hm
  · rw [hm (p + 2) hp]
    exact hC.mono_mem hm

/-- Raising the bound keeps a CL_Set instance valid. -/
theorem SetInstAt.mono {p f f' : ℕ} {x : SetInst N} (h : SetInstAt w m p x f) (hf : f ≤ f') :
    SetInstAt w m p x f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.1.mono hf, h.2.2.2.mono hf⟩

/-- **The representation determines the CL_Set instance.** -/
theorem SetInstAt.unique {p f f' : ℕ} {x x' : SetInst N} (h : SetInstAt w m p x f)
    (h' : SetInstAt w m p x' f') : x = x' := by
  obtain ⟨L, A, C⟩ := x
  obtain ⟨L', A', C'⟩ := x'
  have e₁ : L = L' := h.2.1.unique h'.2.1
  have e₂ : A = A' := h.2.2.1.unique h'.2.2.1
  have e₃ : C = C' := h.2.2.2.unique h'.2.2.2
  rw [e₁, e₂, e₃]

end SetAt

end ShortestVectorLIP.WordRAM.SW19W
