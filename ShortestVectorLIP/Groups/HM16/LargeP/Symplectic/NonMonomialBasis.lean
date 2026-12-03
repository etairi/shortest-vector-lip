import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomialStructure

/-!
# `r = 2`, `-1` a non-square: the basis of a non-monomial `N` (M5, WS5)

Given the data `NMData N D₁ S i j w` of `NonMonomialStructure.lean` (`N = S Z D₁ {1, i, j, ij}`,
`D₁` fixing `w`, `i² = j² = -1`, `ij = -ji`), and an isomorphism `ψ : 𝔽₂^m ≅ S`
(`nm_exists_psi`), the vectors `ψ(a) w`, `ψ(a) (i w)` (`a ∈ 𝔽₂^m`) form a basis of `V`
(`nm_basis`): they are eigenvectors of `D₁` with the characters `d ↦ ⁅d, ψ(a)⁆` (distinct by
the pairing) and of the endomorphism `u` with the eigenvalues `±ε`, hence linearly independent,
and they span an `N`-invariant subspace. This is [HP16, Theorem 5.13(2)] in the form needed
(`docs/notes/M5-WS5-review.md`, §B.5, steps 2 and 4; the blocks `ψ(a) span {w, i w}` are the
`W_s` there).

The scalar of a commutator `⁅d, s⁆ ∈ Z` is `nmLam d s`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

section Lam

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]

/-- The scalar of the commutator `⁅d, s⁆` (`0` if it is not a scalar). -/
noncomputable def nmLam (d s : V ≃ₗ[F] V) : F := by
  classical
  exact if h : ⁅d, s⁆ ∈ scalarSubgroup F V then scalarHom (⟨_, h⟩ : scalarSubgroup F V) else 0

theorem nmLam_spec {d s : V ≃ₗ[F] V} (h : ⁅d, s⁆ ∈ scalarSubgroup F V) (v : V) :
    ⁅d, s⁆ v = nmLam d s • v := by
  rw [nmLam, dite_eq_left_of_eq_true (eq_true h)]
  exact scalarHom_spec (⟨_, h⟩ : scalarSubgroup F V) v

/-- `d s = λ s d` with `λ = nmLam d s`. -/
theorem nmLam_apply {d s : V ≃ₗ[F] V} (h : ⁅d, s⁆ ∈ scalarSubgroup F V) (v : V) :
    d (s v) = nmLam d s • s (d v) := by
  have e : d * s = ⁅d, s⁆ * (s * d) := by
    rw [commutatorElement_def]
    group
  have := congrArg (fun g : V ≃ₗ[F] V => g v) e
  change d (s v) = ⁅d, s⁆ (s (d v)) at this
  rw [this, nmLam_spec h]

theorem nmLam_mul {d s t : V ≃ₗ[F] V} (hs : ⁅d, s⁆ ∈ scalarSubgroup F V)
    (ht : ⁅d, t⁆ ∈ scalarSubgroup F V) : nmLam d (s * t) = nmLam d s * nmLam d t := by
  have e : ⁅d, s * t⁆ = ⁅d, s⁆ * ⁅d, t⁆ :=
    symp_commutator_mul_right (commute_of_mem_scalarSubgroup ht s).eq
  have hst : ⁅d, s * t⁆ ∈ scalarSubgroup F V := by
    rw [e]
    exact (scalarSubgroup F V).mul_mem hs ht
  refine symp_scalar_unique (nmLam_spec hst) fun v => ?_
  rw [e]
  change ⁅d, s⁆ (⁅d, t⁆ v) = _
  rw [nmLam_spec ht, map_smul, nmLam_spec hs, smul_smul, mul_comm]

theorem nmLam_of_comm {d s : V ≃ₗ[F] V} (h : d * s = s * d) : nmLam d s = 1 := by
  have h1 : ⁅d, s⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr h
  have hm : ⁅d, s⁆ ∈ scalarSubgroup F V := by
    rw [h1]
    exact (scalarSubgroup F V).one_mem
  refine symp_scalar_unique (nmLam_spec hm) fun v => ?_
  rw [h1, one_smul]
  rfl

theorem comm_of_nmLam {d s : V ≃ₗ[F] V} (h : ⁅d, s⁆ ∈ scalarSubgroup F V)
    (h1 : nmLam d s = 1) : d * s = s * d := by
  refine commutatorElement_eq_one_iff_mul_comm.mp (LinearEquiv.ext fun v => ?_)
  rw [nmLam_spec h, h1, one_smul]
  rfl

theorem nmLam_sq {d s : V ≃ₗ[F] V} (h : ⁅d, s⁆ ∈ scalarSubgroup F V) (hs : s ^ 2 = 1) :
    nmLam d s * nmLam d s = 1 := by
  rw [← nmLam_mul h h, ← pow_two, hs]
  exact nmLam_of_comm (by rw [mul_one, one_mul])

end Lam

section Psi

/-- **An isomorphism `𝔽₂^m ≅ S`** for a finite elementary abelian `2`-group `S`. -/
theorem nm_exists_psi {Γ : Type*} [Group Γ] [Finite Γ] {S : Subgroup Γ}
    (hcomm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) (hsq : ∀ s ∈ S, s ^ 2 = 1) :
    ∃ m : ℕ, ∃ ψ : (Fin m → ZMod 2) → Γ, (∀ a, ψ a ∈ S) ∧ (∀ a b, ψ (a + b) = ψ a * ψ b) ∧
      Function.Injective ψ ∧ ∀ s ∈ S, ∃ a, ψ a = s := by
  let _ : CommGroup S := { (inferInstance : Group S) with
    mul_comm := fun s t => Subtype.ext (hcomm s s.2 t t.2) }
  obtain ⟨m, ⟨φ⟩⟩ := symp_exists_addEquiv_pi (W := Additive S) Nat.prime_two (fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by
      rw [Subgroup.coe_pow]
      exact hsq _ (Additive.toMul x).2))
  refine ⟨m, fun a => ((Additive.toMul (φ.symm a) : S) : Γ), fun a => (Additive.toMul (φ.symm a)).2,
    fun a b => ?_, fun a b h => ?_, fun s hs => ⟨φ (Additive.ofMul ⟨s, hs⟩), ?_⟩⟩
  · simp [map_add, toMul_add]
  · exact φ.symm.injective (Additive.toMul.injective (Subtype.ext h))
  · simp

end Psi

section Basis

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The vectors `ψ(a) w` (`ℓ = 0`) and `ψ(a) (i w)` (`ℓ = 1`). -/
def nmVec {W : Type*} (ψ : W → V ≃ₗ[F] V) (i : V ≃ₗ[F] V) (w : V) (p : W × Fin 2) : V :=
  ψ p.1 (if p.2 = 0 then w else i w)

theorem nmVec_zero {W : Type*} (ψ : W → V ≃ₗ[F] V) (i : V ≃ₗ[F] V) (w : V) (a : W) :
    nmVec ψ i w (a, 0) = ψ a w := by
  simp [nmVec]

theorem nmVec_one {W : Type*} (ψ : W → V ≃ₗ[F] V) (i : V ≃ₗ[F] V) (w : V) (a : W) :
    nmVec ψ i w (a, 1) = ψ a (i w) := by
  simp [nmVec]

theorem nm_fin2_cases (ℓ : Fin 2) : ℓ = 0 ∨ ℓ = 1 := by
  fin_cases ℓ <;> simp

variable [Nontrivial V] {N D₁ S : Subgroup (V ≃ₗ[F] V)} {i j : V ≃ₗ[F] V} {w : V} {m : ℕ}
  {ψ : (Fin m → ZMod 2) → V ≃ₗ[F] V}

omit [Nontrivial V] in
/-- `ψ(0) = 1`. -/
theorem nm_psi_zero (hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b) : ψ 0 = 1 := by
  have := hψadd 0 0
  rw [add_zero] at this
  exact (mul_eq_left.mp this.symm)

omit [Nontrivial V] in
/-- `ψ(a) ψ(b) x = ψ(a + b) x`. -/
theorem nm_psi_apply (hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (a b : Fin m → ZMod 2) (x : V) :
    ψ a (ψ b x) = ψ (a + b) x := by
  rw [hψadd]
  rfl

/-- `D₁` acts on `ψ(a) span {w, i w}` by the scalar `⁅d, ψ(a)⁆`. -/
theorem nm_D₁_apply (hset : SympSetting (scalarSubgroup F V) N 2) (hd : NMData N D₁ S i j w)
    (hψS : ∀ a, ψ a ∈ S) {d : V ≃ₗ[F] V} (hdD : d ∈ D₁) (p : (Fin m → ZMod 2) × Fin 2) :
    d (nmVec ψ i w p) = nmLam d (ψ p.1) • nmVec ψ i w p := by
  obtain ⟨a, ℓ⟩ := p
  simp only [nmVec]
  rw [nmLam_apply (hset.comm d (hd.D₁_le hdD) _ (hd.S_le (hψS a)))]
  congr 2
  rcases nm_fin2_cases ℓ with rfl | rfl
  · simp [hd.fix d hdD]
  · have := congrArg (fun g : V ≃ₗ[F] V => g w) (hd.D₁_i d hdD)
    change d (i w) = i (d w) at this
    simp [this, hd.fix d hdD]

/-- The characters of `D₁` on the blocks are distinct. -/
theorem nm_lam_injective (hset : SympSetting (scalarSubgroup F V) N 2)
    (hd : NMData N D₁ S i j w) (hψS : ∀ a, ψ a ∈ S) (hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψinj : Function.Injective ψ) {a b : Fin m → ZMod 2}
    (h : ∀ d ∈ D₁, nmLam d (ψ a) = nmLam d (ψ b)) : a = b := by
  have hmem : ∀ d ∈ D₁, ∀ c, ⁅d, ψ c⁆ ∈ scalarSubgroup F V := fun d hdD c =>
    hset.comm d (hd.D₁_le hdD) _ (hd.S_le (hψS c))
  have hab : ψ (a + b) = 1 := by
    refine hd.pair _ (hψS _) fun d hdD => comm_of_nmLam (hmem d hdD _) ?_
    rw [hψadd, nmLam_mul (hmem d hdD a) (hmem d hdD b), h d hdD]
    exact nmLam_sq (hmem d hdD b) (hd.S_sq _ (hψS b))
  have h0 : a + b = 0 := hψinj (hab.trans (nm_psi_zero hψadd).symm)
  funext k
  have := congrFun h0 k
  rw [Pi.add_apply, Pi.zero_apply] at this
  revert this
  generalize a k = x
  generalize b k = y
  revert x y
  decide

/-- **The basis** ([HP16, Theorem 5.13(2)]; review §B.5, steps 2, 4): the vectors
`ψ(a) w`, `ψ(a) (i w)` are linearly independent and span `V`. -/
theorem nm_basis (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (hset : SympSetting (scalarSubgroup F V) N 2) (hirr : IsIrreducibleLin N)
    (hd : NMData N D₁ S i j w) (hψS : ∀ a, ψ a ∈ S) (hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψinj : Function.Injective ψ) (hψsurj : ∀ s ∈ S, ∃ a, ψ a = s) :
    LinearIndependent F (nmVec ψ i w) ∧ Submodule.span F (Set.range (nmVec ψ i w)) = ⊤ := by
  classical
  have h2 : (2 : F) ≠ 0 := by
    have := nsq_natCast_ne_zero (F := F) hp hsq (n := 2) (by norm_num)
    exact_mod_cast this
  have hiw0 : i w ≠ 0 := fun h => hd.w_ne (i.injective (h.trans (map_zero i).symm))
  have hψS' : ∀ a v, ψ a (i v) = i (ψ a v) := fun a v => by
    have := congrArg (fun g : V ≃ₗ[F] V => g v) (hd.S_i _ (hψS a))
    exact this
  have hψj : ∀ a v, ψ a (j v) = j (ψ a v) := fun a v => by
    have := congrArg (fun g : V ≃ₗ[F] V => g v) (hd.S_j _ (hψS a))
    exact this
  constructor
  · obtain ⟨u, ε, hε0, huD, huS, huw, huiw⟩ := hd.sep
    have hεne : ε ≠ -ε := by
      intro h
      apply hε0
      have : (2 : F) * ε = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2
    let f : Option D₁ → Module.End F V := fun o =>
      o.elim u fun d => ((d : V ≃ₗ[F] V) : V →ₗ[F] V)
    let χ : (Fin m → ZMod 2) × Fin 2 → Option D₁ → F := fun p o =>
      o.elim (if p.2 = 0 then ε else -ε) fun d => nmLam (d : V ≃ₗ[F] V) (ψ p.1)
    refine symp_linearIndependent_of_char f ?_ χ ?_ (nmVec ψ i w) ?_ ?_
    · rintro (_ | d) (_ | d')
      · exact Commute.refl _
      · exact LinearMap.ext fun v => huD d' d'.2 v
      · exact (LinearMap.ext fun v => huD d d.2 v : u * _ = _ * u).symm
      · exact LinearMap.ext fun v => congrArg (fun g : V ≃ₗ[F] V => g v)
          (hd.D₁_comm d d.2 d' d'.2)
    · rintro ⟨a, ℓ⟩ ⟨b, ℓ'⟩ h
      have hℓ : ℓ = ℓ' := by
        have := congrFun h none
        simp only [χ, Option.elim] at this
        rcases nm_fin2_cases ℓ with rfl | rfl <;> rcases nm_fin2_cases ℓ' with rfl | rfl
        · rfl
        · simp at this
          exact absurd this hεne
        · simp at this
          exact absurd this.symm hεne
        · rfl
      have hab : a = b := nm_lam_injective hset hd hψS hψadd hψinj fun d hdD => by
        have := congrFun h (some ⟨d, hdD⟩)
        simpa [χ] using this
      rw [hℓ, hab]
    · rintro ⟨a, ℓ⟩ h0
      simp only [nmVec] at h0
      have := (ψ a).injective (h0.trans (map_zero _).symm)
      rcases nm_fin2_cases ℓ with rfl | rfl
      · exact hd.w_ne (by simpa using this)
      · exact hiw0 (by simpa using this)
    · rintro ⟨a, ℓ⟩ (_ | d)
      · simp only [f, χ, Option.elim, nmVec]
        rw [huS _ (hψS a)]
        rcases nm_fin2_cases ℓ with rfl | rfl
        · simp [huw]
        · simp [huiw]
      · exact nm_D₁_apply hset hd hψS d.2 (a, ℓ)
  · set U := Submodule.span F (Set.range (nmVec ψ i w)) with hU
    have hgen : ∀ p, nmVec ψ i w p ∈ U := fun p => Submodule.subset_span ⟨p, rfl⟩
    have hmap : ∀ f : V →ₗ[F] V, (∀ p, f (nmVec ψ i w p) ∈ U) → ∀ x ∈ U, f x ∈ U := by
      intro f hf x hx
      have : U ≤ U.comap f := Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact hf p)
      exact this hx
    obtain ⟨α, β, hjw⟩ := hd.jw
    have hS : ∀ s ∈ S, ∀ x ∈ U, s x ∈ U := by
      intro s hs
      obtain ⟨t, rfl⟩ := hψsurj s hs
      refine hmap (ψ t : V →ₗ[F] V) fun p => ?_
      change ψ t (nmVec ψ i w p) ∈ U
      simp only [nmVec]
      rw [nm_psi_apply hψadd]
      exact hgen (t + p.1, p.2)
    have hZ : ∀ z ∈ scalarSubgroup F V, ∀ x ∈ U, z x ∈ U := by
      rintro z ⟨c, hc⟩ x hx
      rw [hc]
      exact U.smul_mem c hx
    have hD : ∀ d ∈ D₁, ∀ x ∈ U, d x ∈ U := fun d hdD =>
      hmap (d : V →ₗ[F] V) fun p => by
        change d (nmVec ψ i w p) ∈ U
        rw [nm_D₁_apply hset hd hψS hdD]
        exact U.smul_mem _ (hgen p)
    have hI : ∀ x ∈ U, i x ∈ U := hmap (i : V →ₗ[F] V) fun p => by
      change i (nmVec ψ i w p) ∈ U
      obtain ⟨a, ℓ⟩ := p
      rcases nm_fin2_cases ℓ with rfl | rfl
      · rw [nmVec_zero, ← hψS', ← nmVec_one ψ i w a]
        exact hgen _
      · rw [nmVec_one, ← hψS', hd.i_sq, map_neg, ← nmVec_zero ψ i w a]
        exact U.neg_mem (hgen _)
    have hJ : ∀ x ∈ U, j x ∈ U := hmap (j : V →ₗ[F] V) fun p => by
      change j (nmVec ψ i w p) ∈ U
      obtain ⟨a, ℓ⟩ := p
      rcases nm_fin2_cases ℓ with rfl | rfl
      · rw [nmVec_zero, ← hψj, hjw, map_add, map_smul, map_smul, ← nmVec_one ψ i w a,
          ← nmVec_zero ψ i w a]
        exact U.add_mem (U.smul_mem _ (hgen _)) (U.smul_mem _ (hgen _))
      · rw [nmVec_one, ← hψj, nmAnti_symm hd.anti, hjw, map_add, map_smul, map_smul, hd.i_sq,
          map_neg, map_add, map_smul, map_smul, map_neg, ← nmVec_one ψ i w a,
          ← nmVec_zero ψ i w a]
        exact U.neg_mem (U.add_mem (U.smul_mem _ (hgen _)) (U.smul_mem _ (U.neg_mem (hgen _))))
    have hinv : IsInvariantLin N U := by
      intro n hn x hx
      obtain ⟨s, hs, z, hz, d, hdD, q, hq, rfl⟩ := hd.decomp n hn
      have hqx : q x ∈ U := by
        rcases hq with rfl | rfl | rfl | rfl
        · exact hx
        · exact hI x hx
        · exact hJ x hx
        · exact hI _ (hJ x hx)
      exact hS s hs _ (hZ z hz _ (hD d hdD _ hqx))
    rcases hirr.2 U hinv with h | h
    · exfalso
      have := hgen (0, 0)
      rw [h, Submodule.mem_bot, nmVec_zero, nm_psi_zero hψadd] at this
      exact hd.w_ne this
    · exact h

end Basis

end ShortestVectorLIP.HM16
