import ShortestVectorLIP.WordRAM.KL90.RepW3

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the candidates of the search

Level-F facts about the search `pickIdx O s t (searchCands O T s)` of
`Algorithm/KL90/RepSearch.lean` used by its word-RAM program, and the word-RAM pieces of one
candidate. No result of the paper is proved here.

## Level F

* `find?_eq_range`: a search through a list is a search through its indices;
* `getD_flatMap_uniform`, `length_flatMap_uniform`: entries of a `flatMap` whose blocks have a
  common length `m` (entry `k` is entry `k % m` of block `k / m`);
* `getD_bruteCands`: candidate `k` of the brute force is `[E[k / |E|], E[k % |E|]]`;
* `getD_kantorCands`: candidate `k` of Kantor's search is the join of two three-point stabilizers
  through the base-`p` digits of `k`;
* `length_elements_le`: the enumeration of the elements of `⟨T⟩` has at most `|⟨T⟩|` entries.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section SearchF

/-- **A search through a list is a search through its indices.** -/
theorem find?_eq_range {α : Type*} (d : α) (Q : α → Bool) :
    ∀ L : List α, L.find? Q =
      ((List.range L.length).find? (fun k => Q (L.getD k d))).map (fun k => L.getD k d)
  | [] => rfl
  | a :: L => by
    rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_cons,
      List.getD_cons_zero]
    cases h : Q a
    · simp only [List.find?_map, find?_eq_range d Q L, Option.map_map]
      rfl
    · rfl

/-- The length of a `flatMap` whose blocks have a common length. -/
theorem length_flatMap_uniform {α β : Type*} (f : α → List β) (m : ℕ) :
    ∀ (X : List α), (∀ x ∈ X, (f x).length = m) → (X.flatMap f).length = X.length * m
  | [], _ => by simp
  | x :: X, hf => by
    rw [List.flatMap_cons, List.length_append, hf x List.mem_cons_self,
      length_flatMap_uniform f m X (fun y hy => hf y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **Entries of a `flatMap` with blocks of a common length `m`**: entry `k` is entry `k % m` of
block `k / m`. -/
theorem getD_flatMap_uniform {α β : Type*} (f : α → List β) (m : ℕ) (dx : α) (d : β) :
    ∀ (X : List α), (∀ x ∈ X, (f x).length = m) → ∀ k, k < X.length * m →
      (X.flatMap f).getD k d = (f (X.getD (k / m) dx)).getD (k % m) d
  | [], _, k, hk => by simp at hk
  | x :: X, hf, k, hk => by
    have hm := hf x List.mem_cons_self
    rw [List.flatMap_cons]
    by_cases hkm : k < m
    · rw [List.getD_append _ _ _ _ (by rw [hm]; exact hkm), Nat.div_eq_of_lt hkm,
        Nat.mod_eq_of_lt hkm, List.getD_cons_zero]
    · have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hk
        · exact h
      rw [List.getD_append_right _ _ _ _ (by rw [hm]; omega), hm]
      have hk' : k - m < X.length * m := by
        rw [List.length_cons, Nat.succ_mul] at hk; omega
      rw [getD_flatMap_uniform f m dx d X (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (k - m) hk']
      have e1 : k / m = (k - m) / m + 1 := by
        rw [← Nat.sub_add_cancel (show m ≤ k by omega)]
        rw [Nat.add_div_right _ hm0, Nat.sub_add_cancel (show m ≤ k by omega)]
      have e2 : k % m = (k - m) % m := by
        conv_lhs => rw [← Nat.sub_add_cancel (show m ≤ k by omega)]
        exact Nat.add_mod_right _ _
      rw [e1, e2, List.getD_cons_succ]

variable (O : MembershipOracle) {p : ℕ}

/-- **Candidate `k` of the brute force**: `[E[k / |E|], E[k % |E|]]`, `E = elementsList T fuel`. -/
theorem getD_bruteCands (T : List (Equiv.Perm (Fin p))) (fuel k : ℕ)
    (hk : k < (elementsList T fuel).length * (elementsList T fuel).length) :
    (bruteCands T fuel).getD k [] =
      [(elementsList T fuel).getD (k / (elementsList T fuel).length) 1,
        (elementsList T fuel).getD (k % (elementsList T fuel).length) 1] := by
  unfold bruteCands
  rw [getD_flatMap_uniform _ _ 1 [] _ (fun x _ => List.length_map _) k hk]
  have hpos : 0 < (elementsList T fuel).length := by
    rcases Nat.eq_zero_or_pos (elementsList T fuel).length with h | h
    · rw [h] at hk; simp at hk
    · exact h
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact Nat.mod_lt _ hpos),
    List.getElem_map, ← List.getD_eq_getElem _ 1]

/-- The number of brute-force candidates. -/
theorem length_bruteCands (T : List (Equiv.Perm (Fin p))) (fuel : ℕ) :
    (bruteCands T fuel).length = (elementsList T fuel).length * (elementsList T fuel).length :=
  length_flatMap_uniform _ _ _ fun _ _ => List.length_map _

/-- An entry of `finRange p` read with a default. -/
theorem val_getD_finRange {i : ℕ} (hi : i < p) (x : Fin p) :
    ((List.finRange p).getD i x).val = i := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_finRange]; exact hi), List.getElem_finRange]
  rfl

/-- **Candidate `k` of Kantor's search** (`k < p⁵`): the join of the pointwise stabilizers of
`x, y₁, y₂` and of `y₃, y₄, y₅`, where `y₁ … y₅` are the base-`p` digits of `k` (most significant
first), as computed by successive divisions by `p⁴, p³, p², p`. -/
theorem getD_kantorCands (T : List (Equiv.Perm (Fin p))) (x : Fin p) (k : ℕ)
    (hk : k < p * (p * (p * (p * p)))) :
    ∃ βs₁ βs₂ : List (Fin p),
      βs₁.map Fin.val = [x.val, k / (p * (p * (p * p))), k % (p * (p * (p * p))) / (p * (p * p))] ∧
      βs₂.map Fin.val = [k % (p * (p * (p * p))) % (p * (p * p)) / (p * p),
        k % (p * (p * (p * p))) % (p * (p * p)) % (p * p) / p,
        k % (p * (p * (p * p))) % (p * (p * p)) % (p * p) % p] ∧
      (kantorCands O T x).getD k [] =
        (PermGroup.pstabChain O T βs₁).perms ++ (PermGroup.pstabChain O T βs₂).perms := by
  have hp : 0 < p := Fin.pos x
  have L : ∀ (m : ℕ) (g : Fin p → List (List (Equiv.Perm (Fin p)))), (∀ y, (g y).length = m) →
      ((List.finRange p).flatMap g).length = p * m := fun m g hg => by
    rw [length_flatMap_uniform g m _ (fun y _ => hg y), List.length_finRange]
  have L5 : ∀ (g : Fin p → List (Equiv.Perm (Fin p))), ((List.finRange p).map g).length = p :=
    fun g => by rw [List.length_map, List.length_finRange]
  have hm2p : 0 < p * p := Nat.mul_pos hp hp
  have hm3p : 0 < p * (p * p) := Nat.mul_pos hp hm2p
  have hm4p : 0 < p * (p * (p * p)) := Nat.mul_pos hp hm3p
  have h1 : k / (p * (p * (p * p))) < p := (Nat.div_lt_iff_lt_mul hm4p).2 hk
  have h2 : k % (p * (p * (p * p))) / (p * (p * p)) < p :=
    (Nat.div_lt_iff_lt_mul hm3p).2 (Nat.mod_lt _ hm4p)
  have h3 : k % (p * (p * (p * p))) % (p * (p * p)) / (p * p) < p :=
    (Nat.div_lt_iff_lt_mul hm2p).2 (Nat.mod_lt _ hm3p)
  have h4 : k % (p * (p * (p * p))) % (p * (p * p)) % (p * p) / p < p :=
    (Nat.div_lt_iff_lt_mul hp).2 (Nat.mod_lt _ hm2p)
  have h5 : k % (p * (p * (p * p))) % (p * (p * p)) % (p * p) % p < p := Nat.mod_lt _ hp
  refine ⟨[x, (List.finRange p).getD (k / (p * (p * (p * p)))) x,
      (List.finRange p).getD (k % (p * (p * (p * p))) / (p * (p * p))) x],
    [(List.finRange p).getD (k % (p * (p * (p * p))) % (p * (p * p)) / (p * p)) x,
      (List.finRange p).getD (k % (p * (p * (p * p))) % (p * (p * p)) % (p * p) / p) x,
      (List.finRange p).getD (k % (p * (p * (p * p))) % (p * (p * p)) % (p * p) % p) x],
    by simp only [List.map_cons, List.map_nil, val_getD_finRange h1, val_getD_finRange h2],
    by simp only [List.map_cons, List.map_nil, val_getD_finRange h3, val_getD_finRange h4,
      val_getD_finRange h5], ?_⟩
  unfold kantorCands
  rw [getD_flatMap_uniform _ (p * (p * (p * p))) x [] _
    (fun _ _ => L _ _ fun _ => L _ _ fun _ => L _ _ fun _ => L5 _) k
    (by rw [List.length_finRange]; exact hk)]
  rw [getD_flatMap_uniform _ (p * (p * p)) x [] _
    (fun _ _ => L _ _ fun _ => L _ _ fun _ => L5 _) _
    (by rw [List.length_finRange]; exact Nat.mod_lt _ hm4p)]
  rw [getD_flatMap_uniform _ (p * p) x [] _ (fun _ _ => L _ _ fun _ => L5 _) _
    (by rw [List.length_finRange]; exact Nat.mod_lt _ hm3p)]
  rw [getD_flatMap_uniform _ p x [] _ (fun _ _ => L5 _) _
    (by rw [List.length_finRange]; exact Nat.mod_lt _ hm2p)]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_finRange]; exact h5),
    List.getElem_map, PermGroup.map_fst_pstab, PermGroup.map_fst_pstab,
    ← List.getD_eq_getElem _ x]

end SearchF

/-! ### Level F: the enumeration of the elements -/

section ElemsF

variable (O : MembershipOracle) {p : ℕ}

/-- The enumeration of the elements of `⟨T⟩` has at most `|⟨T⟩|` entries. -/
theorem length_elementsList_le (T : List (Equiv.Perm (Fin p))) (fuel : ℕ) :
    (elementsList T fuel).length ≤ Nat.card (closureList T) := by
  classical
  have := Fintype.ofFinite (closureList T)
  have hnd : (elementsList T fuel).Nodup :=
    nodup_orbitPts_of_eq (fun a b => by simp [eqRel]) (actRel_eqRel (X := Equiv.Perm (Fin p)) T)
      [1] fuel
  have hmem : ∀ g ∈ elementsList T fuel, g ∈ closureList T := fun g hg =>
    mem_closureList_of_mem_elementsList hg
  let L' := (elementsList T fuel).attach.map fun g => (⟨g.1, hmem g.1 g.2⟩ : closureList T)
  have hnd' : L'.Nodup := (List.nodup_attach.2 hnd).map fun a b h =>
    Subtype.ext (by simpa using h)
  calc (elementsList T fuel).length = L'.length := by simp [L']
    _ ≤ Fintype.card (closureList T) := hnd'.length_le_card
    _ = Nat.card (closureList T) := Nat.card_eq_fintype_card.symm

/-- **The capped enumeration of the elements** is `elementsList T cap` when `|⟨T⟩| ≤ cap`. -/
theorem elementsCap_eq (T : List (Equiv.Perm (Fin p))) {cap : ℕ}
    (h : PermGroup.order O T ≤ cap) :
    (actOrbitCap eqRel T [1] cap cap).map Prod.fst = elementsList T cap := by
  have hlen : (KL90.actOrbit (eqRel (X := Equiv.Perm (Fin p))) T [1] cap).length ≤ cap := by
    have := length_elementsList_le T cap
    rw [← PermGroup.order_eq_card O T] at this
    unfold elementsList orbitPts at this
    rw [List.length_map] at this
    omega
  rw [actOrbitCap_eq_of_le hlen]
  rfl

end ElemsF

/-! ### `IdxTestW`: the index test `s / |⟨H⟩| = t` -/

namespace IdxTestW

open IsAltTestW AltDegW

variable {O : MembershipOracle}

/-- **The index test**: `order O H` (`OrderW`), `s / order O H` (`divPart`), `t` as a block
(`NatOfWord`) and the comparison (`NatCmp`); `ord = 1` iff `s / |⟨H⟩| = t`. -/
def program (C : MembershipCode O) : Code .standard (48 + K C) := ram[
  oS ← pX; oN ← nn; oB ← beta; oH ← half; oF ← frontier; ⟪orderCode C⟫; pB ← oRes;
  frontier ← oF; ⟪divPart⟫;
  wVv ← tdeg; wBeta ← beta; wFr ← frontier; ⟪wordCode⟫; tmp ← wRes; frontier ← wFr;
  cA ← pQ; cB ← tmp; ⟪cmpCode⟫; ord ← cOrd ]

/-- The instruction bound for degree `N` and `h` generators of `H`. -/
def time (C : MembershipCode O) (N h : ℕ) : ℕ :=
  OrderW.time C N h + NatDivMod.time (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.time 3 +
    NatCmp.time (N * N + 1) 3 + 40

/-- The cells used. -/
def alloc (C : MembershipCode O) (N h : ℕ) : ℕ :=
  OrderW.alloc C N h + NatDivMod.alloc (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.alloc 3

set_option maxHeartbeats 4000000 in
/-- **The index test on the word RAM.** With generators `H` of degree `N` at `pX`, a number `s`
(`Nat.log 2 s ≤ N²`) as a block at `pA` below the frontier `f`, `t` (fitting a word) in `tdeg`,
`N` in `nn`, the program sets `ord` to the comparison of `s / |⟨H⟩|` with `t` (`1` iff equal). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + K C)) {N f s t : ℕ}
    {H : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hH : PermListAt w x.mem (x.regs pX) H f) (hs : Holds w x.mem (x.regs pA) s)
    (hse : blockEnd w (x.regs pA) s ≤ f) (hsl : Nat.log 2 s ≤ N * N) (ht : x.regs tdeg = t)
    (htw : Fits w t) (hfit : Fits w (f + alloc C N H.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N H.length) ∧
      y.regs ord = (if s / PermGroup.order O H < t then 0
        else if s / PermGroup.order O H = t then 1 else 2) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N H.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ i : Fin (48 + K C), i.val < 20 → i ≠ pB → i ≠ pQ → i ≠ tmp → i ≠ frontier →
        i ≠ ord → y.regs i = x.regs i := by
  have hal : alloc C N H.length = OrderW.alloc C N H.length +
      NatDivMod.alloc (N * N + 1) (N * N + 1) (N * N + 1) + NatOfWord.alloc 3 := rfl
  have hOA : 4 ≤ OrderW.alloc C N H.length := by
    unfold OrderW.alloc PruneW.alloc NatOfWord.alloc; omega
  unfold program
  wram_exec [hn, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (OrderW.exec C hw (y₁.comap (obankO C)) (N := N) (f := f) (S := H)
      (by show y₁.regs oF = f; subst hy₁; wram_simp)
      (by show y₁.regs oN = N; subst hy₁; wram_simp)
      (by show y₁.regs oB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs oH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs oS) H f; subst hy₁; wram_simp; exact hH)
      (hfit.of_le (by omega)))
    renamed (IsAltTestW.obank_injective le_rfl) with y₂ ⟨⟨hord₂, hlo₂, hend₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  have k₂ : ∀ q : Fin (48 + K C), q.val < 48 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => IsAltTestW.obank_ne le_rfl k q hq
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oF = v := ⟨_, rfl⟩
  have hB₂ : Holds w y₂.mem R (PermGroup.order O H) := by rw [← hR]; exact hord₂
  have hBe₂ : blockEnd w R (PermGroup.order O H) ≤ F₂ := by rw [← hR, ← hF₂]; exact hend₂
  have hRlo : f ≤ R := by rw [← hR]; exact hlo₂
  have hF₂hi : F₂ ≤ f + OrderW.alloc C N H.length := by rw [← hF₂]; exact hhi₂
  have hF₂lo : f ≤ F₂ := by unfold blockEnd at hBe₂; omega
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have r₂ : ∀ q : Fin (48 + K C), q.val < 48 → q.val ≠ 48 → y₂.regs q = x.regs q := by
    intro q hq _
    rw [k₂ q hq]
    subst hy₁; wram_simp
  wram_exec [hR, hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have r₃ : ∀ q : Fin (48 + K C), q.val < 48 → q ≠ pB → q ≠ IsAltTestW.frontier →
      y₃.regs q = x.regs q := by
    intro q hq h1 h2
    subst hy₃; wram_simp
    exact r₂ q hq (by omega)
  have hlB := digitLen_permOrder_le hw O H
  have hsd : digitLen w s ≤ N * N + 1 := (digitLen_le_log hw s).trans (by omega)
  have hDA := div_alloc_mono (show Nat.log 2 s + 1 ≤ N * N + 1 by omega) hsd hlB
  have hDT := div_time_mono (show Nat.log 2 s + 1 ≤ N * N + 1 by omega) hsd hlB
  obtain ⟨y₄, hy₄, hp₄⟩ := divPart_exec hw y₃ (A := s) (B := PermGroup.order O H) (F := F₂)
    (by subst hy₃; wram_simp)
    ((r₃ beta (by simp) (by simp) (by simp)).trans hbeta)
    ((r₃ half (by simp) (by simp) (by simp)).trans hhalf)
    (by rw [em₃, r₃ pA (by simp) (by simp) (by simp)]
        exact hs.of_eqOn fun c _ hc => by rw [m₂ c (by omega)])
    (by rw [r₃ pA (by simp) (by simp) (by simp)]; omega)
    (by rw [em₃]; subst hy₃; wram_simp; exact hB₂)
    (by subst hy₃; wram_simp; exact hBe₂)
    (permOrder_pos O H) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs IsAltTestW.frontier = v := ⟨_, rfl⟩
  have hhi₄ := hp₄.hi
  have hend₄ := hp₄.quo_end
  have hlo₄ := hp₄.quo_lo
  rw [hF₄] at hhi₄ hend₄
  have r₄ : ∀ q : Fin (48 + K C), q.val < 20 → q ≠ pB → q ≠ pQ → q ≠ IsAltTestW.frontier →
      y₄.regs q = x.regs q := fun q hq h1 h2 h3 =>
    (hp₄.keep q hq h2 h3).trans (r₃ q (by omega) h1 h3)
  have y₄t : y₄.regs tdeg = t := by rw [r₄ tdeg (by simp) (by simp) (by simp) (by simp), ht]
  have y₄beta : y₄.regs beta = radix w := by
    rw [r₄ beta (by simp) (by simp) (by simp) (by simp), hbeta]
  have hl3 := digitLen_le_three hw htw
  have fW : Fits w (F₄ + NatOfWord.alloc (digitLen w t)) :=
    hfit.of_le (by unfold NatOfWord.alloc at *; omega)
  wram_exec [y₄t, y₄beta, hF₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hv₅ : y₅.regs wVv = t := by subst hy₅; wram_simp
  wram_call (NatOfWord.exec hw (y₅.comap wbank) (f := F₄)
      (by show y₅.regs wBeta = radix w; subst hy₅; wram_simp)
      (by show y₅.regs wFr = F₄; subst hy₅; wram_simp)
      (by show Fits w (y₅.regs wVv); rw [hv₅]; exact htw)
      (by show Fits w (F₄ + NatOfWord.alloc (digitLen w (y₅.regs wVv))); rw [hv₅]; exact fW))
    renamed (xbank_injective _) with y₆ ⟨⟨hres₆, hhold₆, hend₆, hhi₆, hmem₆, -, -⟩, hframe₆⟩
  have hv₅' : y₅.regs (wbank NatOfWord.vv) = t := hv₅
  rw [hv₅'] at hhold₆ hend₆ hhi₆
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs wFr = v := ⟨_, rfl⟩
  rw [hF₆] at hend₆ hhi₆
  have hres₆' : y₆.regs wRes = F₄ := hres₆
  have k₆ : ∀ i : Fin (48 + K C), i.val < 20 → y₆.regs i = y₅.regs i :=
    fun i hi => hframe₆ i fun j => xbank_ne _ j i (Or.inl hi)
  have y₆pQ : y₆.regs pQ = y₄.regs pQ := by rw [k₆ pQ (by simp)]; subst hy₅; wram_simp
  have hq₆ : Holds w y₆.mem (y₆.regs pQ) (s / PermGroup.order O H) := by
    rw [y₆pQ]
    exact hp₄.quo.of_eqOn fun c _ hc => by
      rw [hmem₆ c (by have := hend₄; unfold blockEnd at hc this; omega), em₅]
  have hqe : blockEnd w (y₆.regs pQ) (s / PermGroup.order O H) ≤ F₄ := by rw [y₆pQ]; exact hend₄
  have hWT : NatOfWord.time (digitLen w t) ≤ NatOfWord.time 3 := by unfold NatOfWord.time; omega
  have hql : digitLen w (s / PermGroup.order O H) ≤ N * N + 1 :=
    (digitLen_mono (Nat.div_le_self _ _)).trans hsd
  have hCT : NatCmp.time (digitLen w (s / PermGroup.order O H)) (digitLen w t) ≤
      NatCmp.time (N * N + 1) 3 := by unfold NatCmp.time; omega
  have fq : Fits w (blockEnd w (y₆.regs pQ) (s / PermGroup.order O H)) := hfit.of_le (by omega)
  have ft : Fits w (blockEnd w F₄ t) := hfit.of_le (by unfold NatOfWord.alloc at *; omega)
  wram_exec [hres₆', hF₆]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  wram_call (NatCmp.exec hw (y₇.comap cbank) (A := s / PermGroup.order O H) (B := t)
      (by show Holds w y₇.mem (y₇.regs cA) _; rw [em₇]; subst hy₇; wram_simp; exact hq₆)
      (by show Holds w y₇.mem (y₇.regs cB) t; rw [em₇]; subst hy₇; wram_simp
          exact hhold₆.of_eqOn fun c _ _ => rfl)
      (by show Fits w (blockEnd w (y₇.regs cA) _); subst hy₇; wram_simp; exact fq)
      (by show Fits w (blockEnd w (y₇.regs cB) t); subst hy₇; wram_simp; exact ft))
    renamed (xbank_injective _) with y₈ ⟨⟨hord₈, hmem₈, -, -, -, -⟩, hframe₈⟩
  have k₈ : ∀ i : Fin (48 + K C), i.val < 20 → y₈.regs i = y₇.regs i :=
    fun i hi => hframe₈ i fun j => xbank_ne _ j i (Or.inl hi)
  have hord₈' : y₈.regs cOrd = (if s / PermGroup.order O H < t then 0
      else if s / PermGroup.order O H = t then 1 else 2) := hord₈
  have y₈fr : y₈.regs IsAltTestW.frontier = F₆ := by
    rw [k₈ _ (by simp)]; subst hy₇; wram_simp
  have hWT' : NatOfWord.time (digitLen w (y₅.regs (wbank NatOfWord.vv))) ≤ NatOfWord.time 3 := by
    rw [hv₅']; exact hWT
  have hWA : NatOfWord.alloc (digitLen w t) ≤ NatOfWord.alloc 3 := by
    unfold NatOfWord.alloc; omega
  have hF₆lo : F₄ ≤ F₆ := by have := hend₆; unfold blockEnd at this; omega
  have hF₄lo : F₂ ≤ F₄ := by have := hend₄; unfold blockEnd at this; omega
  wram_exec [hord₈']
  refine ⟨by unfold time; omega, by wram_simp, by wram_simp [y₈fr]; omega,
    by wram_simp [y₈fr]; unfold NatOfWord.alloc at *; omega,
    fun a ha => by wram_simp; rw [hmem₈, em₇, hmem₆ a (by omega), em₅, hp₄.mem_eq a (by omega),
      em₃, m₂ a ha], fun i hi h1 h2 h3 h4 h5 => ?_⟩
  wram_simp
  rw [k₈ i hi]; subst hy₇; wram_simp
  rw [k₆ i hi]; subst hy₅; wram_simp
  exact r₄ i hi h1 h2 h4

/-- **The index test on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (48 + K C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f s t : ℕ}
    {H : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = N)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hH : PermListAt w x.mem (x.regs (gr pX)) H f) (hs : Holds w x.mem (x.regs (gr pA)) s)
    (hse : blockEnd w (x.regs (gr pA)) s ≤ f) (hsl : Nat.log 2 s ≤ N * N)
    (ht : x.regs (gr tdeg) = t) (htw : Fits w t) (hfit : Fits w (f + alloc C N H.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N H.length) ∧
      y.regs (gr ord) = (if s / PermGroup.order O H < t then 0
        else if s / PermGroup.order O H = t then 1 else 2) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N H.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ i : Fin (48 + K C), i.val < 20 → i ≠ pB → i ≠ pQ → i ≠ tmp → i ≠ frontier →
        i ≠ ord → y.regs (gr i) = x.regs (gr i)) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec C hw (x.comap gr) hf hn hbeta hhalf hH hs hse hsl ht htw hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IdxTestW

end ShortestVectorLIP.WordRAM.KL90W
