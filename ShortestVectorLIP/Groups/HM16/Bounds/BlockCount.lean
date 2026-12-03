import ShortestVectorLIP.Groups.HM16.Bounds.BlockCountData
import ShortestVectorLIP.Groups.HM16.Bounds.PrimeCounts

/-!
# [HM16] for solvable groups: groups permuting `2`-dimensional blocks over `𝔽₂` (M5, WS2)

Let `G ≤ GL(W)` over `𝔽₂` permute `k ≤ 4` distinct `2`-dimensional subspaces `B₀, …, B_{k-1}`
that span `W` (`IsBlockCover2`; no independence is needed). Each `Bᵢ` has three nonzero vectors,
and `G` acts faithfully on the `3k` nonzero block vectors by block-respecting permutations
(`IsBlockCover2.act`). So `G` embeds into `S₃ ≀ S_k`, and the counts of `Bounds/BlockCountData`
give `PrimeCounts G 4 3`, `22 9`, `136 99`, `940 945` for `k = 1, 2, 3, 4`
(`IsBlockCover2.primeCounts_one`, …). In particular `GL(2, 2)`, `GL(2, 2) ≀ S₃` and
`GL(2, 2) ≀ S₄ ≅ S₃ ≀ S₄` ([Ser96, Lemma 2.11]: "`S₃ ≀ S₄` has `939` elements of order `2` and
`944` elements of order `3`").

The combinatorial part: a block-respecting injective map `σ` of `Fin k × Fin 3` is coded by the
list of its block images and the lists of its permutations inside blocks (`bcPi`, `bcFs`);
`σ^[r] = id` makes the code pass `bcCond k r` (`bcCond_of_iterate`), so the codes land in
`bcList k r`. Elements of prime order `r ≥ 5` do not exist, since `r ∤ k!` and `r ∤ 3!`
(`bc_eq_id_of_iterate`).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11).
-/

namespace ShortestVectorLIP.HM16

open Module

/-! ## Block-respecting maps of `Fin k × Fin 3` -/

section Comb

variable {k : ℕ}

/-- `σ` maps each block `{i} × Fin 3` into a single block. -/
def BcResp (σ : Fin k × Fin 3 → Fin k × Fin 3) : Prop :=
  ∀ i j j', (σ (i, j)).1 = (σ (i, j')).1

/-- The block images of `σ`. -/
def bcPi (σ : Fin k × Fin 3 → Fin k × Fin 3) : List ℕ :=
  List.ofFn fun i : Fin k => ((σ (i, 0)).1 : ℕ)

/-- The maps of `σ` inside the blocks. -/
def bcFs (σ : Fin k × Fin 3 → Fin k × Fin 3) : List (List ℕ) :=
  List.ofFn fun i : Fin k => List.ofFn fun j : Fin 3 => ((σ (i, j)).2 : ℕ)

/-- The number of the point `(i, j)`. -/
def bcCode (p : Fin k × Fin 3) : ℕ := 3 * (p.1 : ℕ) + p.2

theorem bc_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem bcTau_bcCode {σ : Fin k × Fin 3 → Fin k × Fin 3} (hσ : BcResp σ)
    (p : Fin k × Fin 3) : bcTau (bcPi σ) (bcFs σ) (bcCode p) = bcCode (σ p) := by
  obtain ⟨i, j⟩ := p
  have h1 : (3 * (i : ℕ) + j) / 3 = i := by omega
  have h2 : (3 * (i : ℕ) + j) % 3 = j := by omega
  simp only [bcTau, bcCode, h1, h2, bcPi, bcFs, bc_getD_ofFn]
  rw [hσ i 0 j]

/-- `σ^[r] = id` makes the code of `σ` pass the check `bcCond k r`. -/
theorem bcCond_of_iterate {σ : Fin k × Fin 3 → Fin k × Fin 3} (hσ : BcResp σ) {r : ℕ}
    (hr : σ^[r] = id) : bcCond k r (bcPi σ) (bcFs σ) = true := by
  have hsc : Function.Semiconj bcCode σ (bcTau (bcPi σ) (bcFs σ)) := fun p =>
    (bcTau_bcCode hσ p).symm
  rw [bcCond, List.all_eq_true]
  intro x hx
  rw [List.mem_range] at hx
  have hp : x = bcCode ((⟨x / 3, by omega⟩, ⟨x % 3, by omega⟩) : Fin k × Fin 3) := by
    simp only [bcCode]; omega
  rw [hp, ← (hsc.iterate_right r) _, hr, id, beq_self_eq_true]

theorem bc_injective_fst {σ : Fin k × Fin 3 → Fin k × Fin 3} (hσ : BcResp σ)
    (hinj : Function.Injective σ) : Function.Injective fun i : Fin k => (σ (i, 0)).1 := by
  intro i i' h
  have hf : Function.Injective fun j : Fin 3 => (σ (i, j)).2 := fun j j' hjj' =>
    congrArg Prod.snd (hinj (Prod.ext ((hσ i j j').trans rfl) hjj'))
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf) (σ (i', 0)).2
  have : σ (i, j) = σ (i', 0) := Prod.ext ((hσ i j 0).trans h) hj
  exact congrArg Prod.fst (hinj this)

theorem bcPermL_complete (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (π : Fin k → Fin k)
    (hπ : Function.Injective π) : (List.ofFn fun i => (π i : ℕ)) ∈ bcPermL k := by
  interval_cases k
  · simp only [List.ofFn_succ, List.ofFn_zero]
    revert π; decide
  · have key : ∀ a b : Fin 2, a ≠ b → [(a : ℕ), b] ∈ bcPermL 2 := by decide
    simp only [List.ofFn_succ, List.ofFn_zero]
    exact key _ _ (hπ.ne (by decide))
  · have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → [(a : ℕ), b, c] ∈ bcPermL 3 := by
      decide
    simp only [List.ofFn_succ, List.ofFn_zero]
    exact key _ _ _ (hπ.ne (by decide)) (hπ.ne (by decide)) (hπ.ne (by decide))
  · have key : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        [(a : ℕ), b, c, d] ∈ bcPermL 4 := by decide
    simp only [List.ofFn_succ, List.ofFn_zero]
    exact key _ _ _ _ (hπ.ne (by decide)) (hπ.ne (by decide)) (hπ.ne (by decide))
      (hπ.ne (by decide)) (hπ.ne (by decide)) (hπ.ne (by decide))

theorem bcPerm3_complete (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    (List.ofFn fun j => (f j : ℕ)) ∈ bcPerm3 := by
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → [(a : ℕ), b, c] ∈ bcPerm3 := by decide
  simp only [List.ofFn_succ, List.ofFn_zero]
  exact key _ _ _ (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))

theorem mem_bcTuples (n : ℕ) (l : List (List ℕ)) (hl : l.length = n)
    (h : ∀ x ∈ l, x ∈ bcPerm3) : l ∈ bcTuples n := by
  induction n generalizing l with
  | zero => rw [List.length_eq_zero_iff.mp hl]; exact List.mem_singleton_self _
  | succ n ih =>
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [bcTuples, List.mem_flatMap]
    refine ⟨a, h a List.mem_cons_self, List.mem_map.mpr ⟨l', ?_, rfl⟩⟩
    exact ih l' (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem a hx)

/-- The code of a block-respecting injective `σ` with `σ^[r] = id` is in `bcList k r`. -/
theorem mem_bcList (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {σ : Fin k × Fin 3 → Fin k × Fin 3}
    (hσ : BcResp σ) (hinj : Function.Injective σ) {r : ℕ} (hr : σ^[r] = id) :
    (bcPi σ, bcFs σ) ∈ bcList k r := by
  rw [bcList, List.mem_flatMap]
  refine ⟨bcPi σ, bcPermL_complete hk1 hk4 _ (bc_injective_fst hσ hinj),
    List.mem_map.mpr ⟨bcFs σ, List.mem_filter.mpr ⟨?_, bcCond_of_iterate hσ hr⟩, rfl⟩⟩
  refine mem_bcTuples k _ (by simp [bcFs]) fun x hx => ?_
  rw [bcFs, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  refine bcPerm3_complete (fun j => (σ (i, j)).2) fun j j' hjj' => ?_
  exact congrArg Prod.snd (hinj (Prod.ext (hσ i j j') hjj'))

theorem bc_code_injective {σ τ : Fin k × Fin 3 → Fin k × Fin 3} (hσ : BcResp σ)
    (hτ : BcResp τ) (h : (bcPi σ, bcFs σ) = (bcPi τ, bcFs τ)) : σ = τ := by
  have h1 := List.ofFn_injective (congrArg Prod.fst h)
  have h2 := List.ofFn_injective (congrArg Prod.snd h)
  funext ⟨i, j⟩
  have e1 := congrFun h1 i
  have e2 := List.ofFn_injective (congrFun h2 i)
  have e2j := congrFun e2 j
  refine Prod.ext ?_ (Fin.ext e2j)
  rw [hσ i j 0, hτ i j 0]
  exact Fin.ext e1

/-- An injective self-map of `Fin n` with `f^[r] = id`, `r` a prime not dividing `n!`, is the
identity. -/
theorem bc_eq_id_of_iterate_fin {n r : ℕ} (hr : r.Prime) (hn : ¬ r ∣ n.factorial)
    {f : Fin n → Fin n} (hf : Function.Injective f) (hfr : f^[r] = id) : f = id := by
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have he : e ^ r = 1 := Equiv.ext fun x => by
    rw [Equiv.Perm.coe_pow]
    exact congrFun hfr x
  have hdvd := orderOf_dvd_of_pow_eq_one he
  have hcard : orderOf e ∣ n.factorial := by
    have := orderOf_dvd_card (x := e)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  rcases (Nat.dvd_prime hr).mp hdvd with h1 | h1
  · rw [orderOf_eq_one_iff] at h1
    funext x
    exact congrArg (fun e : Equiv.Perm (Fin n) => e x) h1
  · exact absurd (h1 ▸ hcard) hn

/-- **No elements of prime order `r ≥ 5`** in `S₃ ≀ S_k`, `k ≤ 4`. -/
theorem bc_eq_id_of_iterate (hk4 : k ≤ 4) {σ : Fin k × Fin 3 → Fin k × Fin 3}
    (hσ : BcResp σ) (hinj : Function.Injective σ) {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hσr : σ^[r] = id) : σ = id := by
  set π : Fin k → Fin k := fun i => (σ (i, 0)).1 with hπdef
  have hfst : ∀ m i j, (σ^[m] (i, j)).1 = π^[m] i := by
    intro m
    induction m with
    | zero => intro i j; rfl
    | succ m ih =>
      intro i j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih i j]
      exact hσ _ _ _
  have hπ : π = id := by
    refine bc_eq_id_of_iterate_fin hr (fun h => ?_) (bc_injective_fst hσ hinj) ?_
    · have := (Nat.Prime.dvd_factorial hr).mp h; omega
    · funext i
      rw [← hfst r i 0, hσr]
      rfl
  have hfix : ∀ i j, (σ (i, j)).1 = i := fun i j => by
    rw [hσ i j 0]; exact congrFun hπ i
  have hsnd : ∀ m i j, σ^[m] (i, j) = (i, (fun j => (σ (i, j)).2)^[m] j) := by
    intro m
    induction m with
    | zero => intro i j; rfl
    | succ m ih =>
      intro i j
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact Prod.ext (hfix _ _) rfl
  funext ⟨i, j⟩
  have hf : (fun j => (σ (i, j)).2) = id := by
    refine bc_eq_id_of_iterate_fin hr (fun h => ?_) (fun j j' hjj' => ?_) ?_
    · have := (Nat.Prime.dvd_factorial hr).mp h; omega
    · exact congrArg Prod.snd (hinj (Prod.ext (hσ i j j') hjj'))
    · funext j
      have := congrArg Prod.snd (hsnd r i j)
      rw [hσr] at this
      exact this.symm
  exact Prod.ext (hfix i j) (congrFun hf j)

end Comb

/-! ## Block covers -/

section Cover

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

/-- `G` permutes the distinct `2`-dimensional subspaces `B₀, …, B_{k-1}`, which span `W`. -/
structure IsBlockCover2 (G : Subgroup (W ≃ₗ[ZMod 2] W)) {k : ℕ}
    (B : Fin k → Submodule (ZMod 2) W) : Prop where
  finrank_eq : ∀ i, finrank (ZMod 2) (B i) = 2
  inj : Function.Injective B
  sup_eq : ⨆ i, B i = ⊤
  perm : ∀ g ∈ G, ∀ i, ∃ j, (B i).map (g : W →ₗ[ZMod 2] W) = B j

namespace IsBlockCover2

variable {G : Subgroup (W ≃ₗ[ZMod 2] W)} {k : ℕ} {B : Fin k → Submodule (ZMod 2) W}
  (hB : IsBlockCover2 G B)
include hB

omit hB in
/-- The nonzero vectors of `Bᵢ`. -/
abbrev Pts (B : Fin k → Submodule (ZMod 2) W) (i : Fin k) : Type _ :=
  {v : W // v ∈ B i ∧ v ≠ 0}

theorem card_pts (i : Fin k) : Nat.card (Pts B i) = 3 := by
  classical
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have hB4 : Nat.card (B i) = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hB.finrank_eq i]
    rfl
  have e : Pts B i ≃ {x : B i // x ≠ 0} :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fintype (B i) := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hB4]

/-- A numbering of the nonzero vectors of `Bᵢ`. -/
noncomputable def num (i : Fin k) : Pts B i ≃ Fin 3 :=
  have : Finite W := Module.finite_of_finite (ZMod 2)
  (Finite.equivFin _).trans (finCongr (hB.card_pts i))

/-- The vector of the point `(i, j)`. -/
noncomputable def pt (p : Fin k × Fin 3) : W :=
  ((hB.num p.1).symm p.2 : Pts B p.1).1

theorem pt_mem (p : Fin k × Fin 3) : hB.pt p ∈ B p.1 :=
  ((hB.num p.1).symm p.2).2.1

theorem pt_ne_zero (p : Fin k × Fin 3) : hB.pt p ≠ 0 :=
  ((hB.num p.1).symm p.2).2.2

theorem eq_of_pt {q q' : Fin k × Fin 3} (h1 : q.1 = q'.1) (h2 : hB.pt q = hB.pt q') :
    q = q' := by
  obtain ⟨i, a⟩ := q
  obtain ⟨i', a'⟩ := q'
  simp only at h1
  subst h1
  have : (hB.num i).symm a = (hB.num i).symm a' := Subtype.ext h2
  rw [(hB.num i).symm.injective this]

/-- The block `g Bᵢ`. -/
noncomputable def idx (g : G) (i : Fin k) : Fin k :=
  (hB.perm g g.2 i).choose

omit [FiniteDimensional (ZMod 2) W] in
theorem map_idx (g : G) (i : Fin k) :
    (B i).map ((g : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W) = B (hB.idx g i) :=
  (hB.perm g g.2 i).choose_spec

omit [FiniteDimensional (ZMod 2) W] in
theorem idx_eq {g : G} {i j : Fin k}
    (h : (B i).map ((g : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W) = B j) : hB.idx g i = j :=
  hB.inj ((hB.map_idx g i).symm.trans h)

theorem mem_idx (g : G) (p : Fin k × Fin 3) :
    (g : W ≃ₗ[ZMod 2] W) (hB.pt p) ∈ B (hB.idx g p.1) := by
  rw [← hB.map_idx]
  exact ⟨hB.pt p, hB.pt_mem p, rfl⟩

/-- **The action on the nonzero block vectors.** -/
noncomputable def act (g : G) (p : Fin k × Fin 3) : Fin k × Fin 3 :=
  (hB.idx g p.1, hB.num (hB.idx g p.1)
    ⟨(g : W ≃ₗ[ZMod 2] W) (hB.pt p), hB.mem_idx g p, fun h =>
      hB.pt_ne_zero p ((g : W ≃ₗ[ZMod 2] W).map_eq_zero_iff.mp h)⟩)

theorem act_fst (g : G) (p : Fin k × Fin 3) : (hB.act g p).1 = hB.idx g p.1 := rfl

theorem pt_act (g : G) (p : Fin k × Fin 3) :
    hB.pt (hB.act g p) = (g : W ≃ₗ[ZMod 2] W) (hB.pt p) := by
  unfold pt act
  rw [Equiv.symm_apply_apply]
  rfl

theorem act_mul (g h : G) : hB.act (g * h) = hB.act g ∘ hB.act h := by
  funext p
  refine hB.eq_of_pt ?_ ?_
  · simp only [act_fst, Function.comp_apply]
    refine hB.idx_eq ?_
    have : (B p.1).map (((g * h : G) : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W) =
        ((B p.1).map ((h : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W)).map
          ((g : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W) := by
      rw [← Submodule.map_comp]; rfl
    rw [this, hB.map_idx, hB.map_idx]
  · rw [Function.comp_apply, pt_act, pt_act, pt_act]
    rfl

theorem act_one : hB.act 1 = id := by
  funext p
  refine hB.eq_of_pt ?_ ?_
  · simp only [act_fst, id]
    refine hB.idx_eq ?_
    rw [Subgroup.coe_one]
    exact Submodule.map_id _
  · rw [pt_act]
    rfl

theorem act_pow (g : G) (n : ℕ) : hB.act (g ^ n) = (hB.act g)^[n] := by
  induction n with
  | zero => rw [pow_zero, act_one]; rfl
  | succ n ih => rw [pow_succ', act_mul, ih, Function.iterate_succ']

theorem act_injective : Function.Injective hB.act := by
  intro g h hgh
  have hpt : ∀ p, (g : W ≃ₗ[ZMod 2] W) (hB.pt p) = (h : W ≃ₗ[ZMod 2] W) (hB.pt p) := by
    intro p
    rw [← pt_act, ← pt_act, hgh]
  have htop : (⊤ : Submodule (ZMod 2) W) ≤ LinearMap.eqLocus
      ((g : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W) ((h : W ≃ₗ[ZMod 2] W) : W →ₗ[ZMod 2] W) := by
    rw [← hB.sup_eq]
    refine iSup_le fun i v hv => LinearMap.mem_eqLocus.mpr ?_
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, map_zero]
    · have := hpt (i, hB.num i ⟨v, hv, hv0⟩)
      simp only [pt, Equiv.symm_apply_apply] at this
      exact this
  exact Subtype.ext (LinearEquiv.ext fun v => LinearMap.mem_eqLocus.mp (htop Submodule.mem_top))

theorem act_resp (g : G) : BcResp (hB.act g) := fun _ _ _ => rfl

theorem act_inj (g : G) : Function.Injective (hB.act g) := by
  have : hB.act g⁻¹ ∘ hB.act g = id := by rw [← act_mul, inv_mul_cancel, act_one]
  exact Function.LeftInverse.injective (congrFun this)

/-- **The count**: `#{g ∈ G | g^r = 1} ≤ |bcList k r|`. -/
theorem card_pow_eq_one_le (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (r : ℕ) :
    Nat.card {g : G // g ^ r = 1} ≤ (bcList k r).length := by
  classical
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have : Finite (W ≃ₗ[ZMod 2] W) :=
    Finite.of_injective (fun g : W ≃ₗ[ZMod 2] W => (g : W → W)) DFunLike.coe_injective
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hinj : Set.InjOn (fun g : G => (bcPi (hB.act g), bcFs (hB.act g)))
      (Finset.univ.filter fun g : G => g ^ r = 1 : Finset G) := by
    intro g _ h _ hgh
    exact hB.act_injective (bc_code_injective (hB.act_resp g) (hB.act_resp h) hgh)
  refine (Finset.card_le_card_of_injOn _ (fun g hg => ?_) hinj).trans
    (List.toFinset_card_le _)
  rw [Finset.mem_coe, Finset.mem_filter] at hg
  rw [Finset.mem_coe, List.mem_toFinset]
  refine mem_bcList hk1 hk4 (hB.act_resp g) (hB.act_inj g) ?_
  rw [← act_pow, hg.2, act_one]

/-- **Prime orders**: only `2` and `3`. -/
theorem prime_orderOf (hk4 : k ≤ 4) (g : G) (hg : (orderOf g).Prime) :
    orderOf g = 2 ∨ orderOf g = 3 := by
  by_contra h
  push Not at h
  have h5 : 5 ≤ orderOf g := by
    have := hg.two_le
    rcases (by omega : orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 ∨ 5 ≤ orderOf g) with
      h' | h' | h' | h'
    · exact absurd h' h.1
    · exact absurd h' h.2
    · rw [h'] at hg; norm_num at hg
    · exact h'
  have hid := bc_eq_id_of_iterate hk4 (hB.act_resp g) (hB.act_inj g) hg h5 (by
    rw [← act_pow, pow_orderOf_eq_one, act_one])
  have : g = 1 := hB.act_injective (hid.trans hB.act_one.symm)
  rw [this, orderOf_one] at hg
  exact Nat.not_prime_one hg

end IsBlockCover2

namespace IsBlockCover2

variable {G : Subgroup (W ≃ₗ[ZMod 2] W)}

theorem primeCounts_one {B : Fin 1 → Submodule (ZMod 2) W} (hB1 : IsBlockCover2 G B) :
    PrimeCounts G 4 3 :=
  ⟨(hB1.card_pow_eq_one_le le_rfl (by norm_num) 2).trans bcList_one_two,
    (hB1.card_pow_eq_one_le le_rfl (by norm_num) 3).trans bcList_one_three,
    hB1.prime_orderOf (by norm_num)⟩

theorem primeCounts_two {B : Fin 2 → Submodule (ZMod 2) W} (hB1 : IsBlockCover2 G B) :
    PrimeCounts G 22 9 :=
  ⟨(hB1.card_pow_eq_one_le (by norm_num) (by norm_num) 2).trans bcList_two_two,
    (hB1.card_pow_eq_one_le (by norm_num) (by norm_num) 3).trans bcList_two_three,
    hB1.prime_orderOf (by norm_num)⟩

theorem primeCounts_three {B : Fin 3 → Submodule (ZMod 2) W} (hB1 : IsBlockCover2 G B) :
    PrimeCounts G 136 99 :=
  ⟨(hB1.card_pow_eq_one_le (by norm_num) (by norm_num) 2).trans bcList_three_two,
    (hB1.card_pow_eq_one_le (by norm_num) (by norm_num) 3).trans bcList_three_three,
    hB1.prime_orderOf (by norm_num)⟩

theorem primeCounts_four {B : Fin 4 → Submodule (ZMod 2) W} (hB1 : IsBlockCover2 G B) :
    PrimeCounts G 940 945 :=
  ⟨(hB1.card_pow_eq_one_le (by norm_num) (by norm_num) 2).trans bcList_four_two,
    (hB1.card_pow_eq_one_le (by norm_num) (by norm_num) 3).trans bcList_four_three,
    hB1.prime_orderOf (by norm_num)⟩

end IsBlockCover2

omit [FiniteDimensional (ZMod 2) W] in
/-- `GL(2, 2)`: every group on a `2`-dimensional space is covered by the single block `⊤`. -/
theorem isBlockCover2_top (G : Subgroup (W ≃ₗ[ZMod 2] W)) (hdim : finrank (ZMod 2) W = 2) :
    IsBlockCover2 G fun _ : Fin 1 => (⊤ : Submodule (ZMod 2) W) where
  finrank_eq _ := by rw [finrank_top, hdim]
  inj i j _ := Subsingleton.elim i j
  sup_eq := iSup_const
  perm g _ i := ⟨i, by rw [Submodule.map_top, LinearMap.range_eq_top.mpr]; exact
    (g : W ≃ₗ[ZMod 2] W).surjective⟩

end Cover

end ShortestVectorLIP.HM16
