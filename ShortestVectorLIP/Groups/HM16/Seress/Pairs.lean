import ShortestVectorLIP.Groups.HM16.Seress.Chain

/-!
# Extraspecial 2-groups in a symplectic basis

Abstract group theory behind the computer-checked cases `(p^a, e) ∈ {(3, 4), (3, 8)}` of
[Ser96, Theorem 2.1] (WS3b, plan `docs/notes/M5-plan.md`, §3.4 step 1). Let `z` be a central
involution of a group `Γ` and `S ≤ Γ` a subgroup with `z ∈ S`, all squares and commutators in
`{1, z}` and centre `{1, z}` (`IsSeressES2`): an extraspecial 2-group of order `2 · 4ⁿ` (for
`S = B` of [Ser96, Lemma 2.2] with `A = {±1}`, see `Seress/Extraspecial.lean`).

* **Pairs.** A pair `(x, y)` with `xy = z yx` and `x² = y² = z^q` (`SeressPair`). The
  centralizer `S ∩ C(x, y)` has index `4` (`IsSeressES2.card_eq`), is again of the same kind
  (`IsSeressES2.cent`), and `S` contains a pair with `q = false` (hyperbolic) as soon as
  `|S| > 8` (`IsSeressES2.exists_hyp_pair`). This is the Witt decomposition of the quadratic
  form `x ↦ x²` on `S/{1, z}` over `𝔽₂`.
* **Chains.** `SeressPairChain z S L`: a list of pairs, each in the centralizer of the previous
  ones, ending at `{1, z}`; it exists for `|S| = 2 · 4^{n+1}` with all pairs hyperbolic except
  possibly the last (`IsSeressES2.exists_chain`).
* **Signatures.** The signature of `f` records which chain points `f` fails to commute with.
  It determines `f` up to `z` (`SeressPairChain.eq_of_sig_eq`) and the square of `f`
  (`SeressPairChain.sq_eq`), so the elements of `S` with prescribed square and prescribed
  commutation with the first chain points are counted on signatures
  (`SeressPairChain.card_chainSet_le`). With the stabilizer-chain bound this gives
  `|N_Γ(S)| ≤ |C_Γ(S) ∩ N| · ∏ₖ 2 |Tₖ|` (`SeressPairChain.card_normalizer_le`), where the
  `|Tₖ|` are computed by `decide`.
-/

namespace ShortestVectorLIP.HM16

/-! ### Combinatorics of signatures (computable) -/

section Comb

/-- The quadratic form of a pair of type `q` on the exponents `(i, j)` of `x^i y^j`:
`(xy)² = z`, `x² = y² = z^q`. -/
def seressQp (q i j : Bool) : Bool := (i && j) || ((i || j) && q)

/-- The quadratic form on signatures: a signature entry `(a, b)` of a pair `(x, y)` records
non-commutation with `x` (`a`) and with `y` (`b`); the element is `x^b y^a` modulo the other
pairs. -/
def seressQ : List Bool → List (Bool × Bool) → Bool
  | q :: qs, c :: cs => seressQp q c.2 c.1 ^^ seressQ qs cs
  | _, _ => false

/-- All signatures of length `n`. -/
def seressAllSigs : ℕ → List (List (Bool × Bool))
  | 0 => [[]]
  | n + 1 => (seressAllSigs n).flatMap fun c =>
      [(false, false) :: c, (false, true) :: c, (true, false) :: c, (true, true) :: c]

/-- Entry `l` of a signature: non-commutation with chain point `l` (`x_{l/2}` for even `l`,
`y_{l/2}` for odd `l`). -/
def seressSigBit : List (Bool × Bool) → ℕ → Bool
  | [], _ => false
  | c :: _, 0 => c.1
  | c :: _, 1 => c.2
  | _ :: cs, k + 2 => seressSigBit cs k

/-- The signature of chain point `k` among `n` pairs: `x_m` fails to commute only with `y_m`,
and `y_m` only with `x_m`. -/
def seressSigPt : ℕ → ℕ → List (Bool × Bool)
  | 0, _ => []
  | n + 1, 0 => (false, true) :: List.replicate n (false, false)
  | n + 1, 1 => (true, false) :: List.replicate n (false, false)
  | n + 1, k + 2 => (false, false) :: seressSigPt n k

/-- The condition on the signature `c` of an element of the `k`-th chain set (types `qs`):
not central, same square as chain point `k`, same commutation with the earlier chain points. -/
def seressChainCond (qs : List Bool) (k : ℕ) (c : List (Bool × Bool)) : Bool :=
  (c != List.replicate qs.length (false, false)) &&
    (seressQ qs c == seressQ qs (seressSigPt qs.length k)) &&
    (List.range k).all fun l => seressSigBit c l == seressSigBit (seressSigPt qs.length k) l

/-- The number of signatures satisfying `seressChainCond qs k`. -/
def seressChainCount (qs : List Bool) (k : ℕ) : ℕ :=
  (seressAllSigs qs.length).countP (seressChainCond qs k)

theorem mem_seressAllSigs {n : ℕ} {c : List (Bool × Bool)} (hc : c.length = n) :
    c ∈ seressAllSigs n := by
  induction n generalizing c with
  | zero => simp_all [seressAllSigs]
  | succ n ih =>
    obtain ⟨⟨a, b⟩, c, rfl⟩ : ∃ d c', c = d :: c' := by
      cases c with
      | nil => simp at hc
      | cons d c' => exact ⟨d, c', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hc
    simp only [seressAllSigs, List.mem_flatMap]
    refine ⟨c, ih hc, ?_⟩
    cases a <;> cases b <;> simp

end Comb

/-! ### Central involutions and `z`-commutation -/

section Group

variable {Γ : Type*} [Group Γ]

/-- `z` is a central involution of `Γ`. -/
structure SeressInvol (z : Γ) : Prop where
  central : ∀ g : Γ, z * g = g * z
  sq : z * z = 1
  ne_one : z ≠ 1

/-- `z ^ b` for a bit `b`. -/
def seressZp (z : Γ) (b : Bool) : Γ := if b then z else 1

/-- `f g = z^ε g f`. -/
def SeressZComm (z f g : Γ) (ε : Bool) : Prop := f * g = seressZp z ε * (g * f)

variable {z : Γ}

theorem seressZp_false : seressZp z false = 1 := rfl

theorem seressZp_true : seressZp z true = z := rfl

theorem seressZComm_one_left (g : Γ) : SeressZComm z 1 g false := by
  simp [SeressZComm, seressZp]

theorem seressZComm_of_commute {f g : Γ} (h : f * g = g * f) : SeressZComm z f g false := by
  simp [SeressZComm, seressZp, h]

namespace SeressInvol

variable (hz : SeressInvol z)
include hz

theorem zp_central (b : Bool) (g : Γ) : seressZp z b * g = g * seressZp z b := by
  cases b
  · simp [seressZp]
  · exact hz.central g

theorem zp_mul (b c : Bool) : seressZp z b * seressZp z c = seressZp z (b ^^ c) := by
  cases b <;> cases c <;> simp [seressZp, hz.sq]

theorem zp_sq (b : Bool) : seressZp z b * seressZp z b = 1 := by
  rw [hz.zp_mul, Bool.xor_self]; rfl

theorem zp_inj {b c : Bool} (h : seressZp z b = seressZp z c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact absurd (h.symm : z = 1) hz.ne_one
  · exact absurd (h : z = 1) hz.ne_one
  · rfl

theorem mul_zp_mul (b : Bool) (f g : Γ) : f * (seressZp z b * g) = seressZp z b * (f * g) := by
  rw [← mul_assoc, ← hz.zp_central b f, mul_assoc]

theorem zcomm_mul_left {f f' g : Γ} {ε ε' : Bool} (h : SeressZComm z f g ε)
    (h' : SeressZComm z f' g ε') : SeressZComm z (f * f') g (ε ^^ ε') := by
  unfold SeressZComm at *
  calc f * f' * g = f * (f' * g) := mul_assoc _ _ _
    _ = f * (seressZp z ε' * (g * f')) := by rw [h']
    _ = seressZp z ε' * (f * g * f') := by rw [hz.mul_zp_mul, mul_assoc]
    _ = seressZp z ε' * (seressZp z ε * (g * f) * f') := by rw [h]
    _ = seressZp z (ε ^^ ε') * (g * (f * f')) := by
      rw [mul_assoc (seressZp z ε), ← mul_assoc (seressZp z ε'), hz.zp_mul, Bool.xor_comm,
        mul_assoc g]

theorem zcomm_symm {f g : Γ} {ε : Bool} (h : SeressZComm z f g ε) : SeressZComm z g f ε := by
  unfold SeressZComm at *
  rw [h, ← mul_assoc, hz.zp_sq, one_mul]

theorem zcomm_inv_left {f g : Γ} {ε : Bool} (h : SeressZComm z f g ε) :
    SeressZComm z f⁻¹ g ε := by
  have hgf : g * f = seressZp z ε * (f * g) := hz.zcomm_symm h
  unfold SeressZComm
  calc f⁻¹ * g = f⁻¹ * (g * f) * f⁻¹ := by group
    _ = f⁻¹ * (seressZp z ε * (f * g)) * f⁻¹ := by rw [hgf]
    _ = seressZp z ε * (f⁻¹ * (f * g) * f⁻¹) := by rw [hz.mul_zp_mul, mul_assoc]
    _ = seressZp z ε * (g * f⁻¹) := by group

theorem zcomm_iff {f g : Γ} {ε : Bool} (h : SeressZComm z f g ε) :
    f * g = g * f ↔ ε = false := by
  unfold SeressZComm at h
  rw [h]
  constructor
  · intro h'
    have : seressZp z ε = 1 := by
      have := congrArg (· * (g * f)⁻¹) h'
      simpa [mul_assoc] using this
    exact (hz.zp_inj (this.trans rfl : seressZp z ε = seressZp z false))
  · rintro rfl
    simp [seressZp]

end SeressInvol

/-! ### Pairs -/

/-- A pair `(x, y)` with `xy = z yx` and `x² = y² = z^q` (hyperbolic for `q = false`). -/
structure SeressPair (z x y : Γ) (q : Bool) : Prop where
  xy : SeressZComm z x y true
  xx : x * x = seressZp z q
  yy : y * y = seressZp z q

/-- `x^i y^j`. -/
def seressPw (x y : Γ) (i j : Bool) : Γ := (if i then x else 1) * (if j then y else 1)

/-- `S` is an extraspecial 2-group with centre `{1, z}`. -/
structure IsSeressES2 (z : Γ) (S : Subgroup Γ) : Prop where
  z_mem : z ∈ S
  sq : ∀ x ∈ S, x * x = 1 ∨ x * x = z
  comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x ∨ x * y = z * (y * x)
  center : ∀ x ∈ S, (∀ y ∈ S, x * y = y * x) → x = 1 ∨ x = z

/-- The centralizer of a pair inside `S`. -/
def seressCent (S : Subgroup Γ) (x y : Γ) : Subgroup Γ := S ⊓ Subgroup.centralizer {x, y}

theorem mem_seressCent {S : Subgroup Γ} {x y f : Γ} :
    f ∈ seressCent S x y ↔ f ∈ S ∧ x * f = f * x ∧ y * f = f * y := by
  simp [seressCent, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]

theorem seressPw_mem {S : Subgroup Γ} {x y : Γ} (hx : x ∈ S) (hy : y ∈ S) (i j : Bool) :
    seressPw x y i j ∈ S := by
  unfold seressPw
  refine S.mul_mem ?_ ?_ <;> split <;> simp_all [S.one_mem]

namespace SeressInvol

variable (hz : SeressInvol z)
include hz

omit hz in
theorem zcomm_ite {f g : Γ} {ε : Bool} (h : SeressZComm z f g ε) (b : Bool) :
    SeressZComm z (if b then f else 1) g (b && ε) := by
  cases b
  · exact seressZComm_one_left g
  · simpa using h

theorem pw_zcomm_x {x y : Γ} {q : Bool} (hp : SeressPair z x y q) (i j : Bool) :
    SeressZComm z (seressPw x y i j) x j := by
  have h1 := zcomm_ite (z := z) (seressZComm_of_commute (rfl : x * x = x * x)) i
  have h2 := zcomm_ite (hz.zcomm_symm hp.xy) j
  have := hz.zcomm_mul_left h1 h2
  rwa [Bool.and_false, Bool.and_true, Bool.false_xor] at this

theorem pw_zcomm_y {x y : Γ} {q : Bool} (hp : SeressPair z x y q) (i j : Bool) :
    SeressZComm z (seressPw x y i j) y i := by
  have h1 := zcomm_ite hp.xy i
  have h2 := zcomm_ite (z := z) (seressZComm_of_commute (rfl : y * y = y * y)) j
  have := hz.zcomm_mul_left h1 h2
  rwa [Bool.and_false, Bool.and_true, Bool.xor_false] at this

theorem pw_commute {x y g : Γ} (hx : x * g = g * x) (hy : y * g = g * y) (i j : Bool) :
    seressPw x y i j * g = g * seressPw x y i j := by
  have h1 := zcomm_ite (z := z) (seressZComm_of_commute hx) i
  have h2 := zcomm_ite (z := z) (seressZComm_of_commute hy) j
  have := hz.zcomm_mul_left h1 h2
  rw [Bool.and_false, Bool.and_false, Bool.xor_false, SeressZComm, seressZp_false,
    one_mul] at this
  exact this

theorem pw_sq {x y : Γ} {q : Bool} (hp : SeressPair z x y q) (i j : Bool) :
    seressPw x y i j * seressPw x y i j = seressZp z (seressQp q i j) := by
  cases i <;> cases j
  · simp [seressPw, seressQp, seressZp]
  · simpa [seressPw, seressQp] using hp.yy
  · simpa [seressPw, seressQp] using hp.xx
  · have hyx : y * x = seressZp z true * (x * y) := hz.zcomm_symm hp.xy
    show (x * y) * (x * y) = seressZp z true
    calc x * y * (x * y) = x * (y * x) * y := by group
      _ = x * (seressZp z true * (x * y)) * y := by rw [hyx]
      _ = seressZp z true * (x * x * (y * y)) := by rw [hz.mul_zp_mul]; group
      _ = seressZp z true := by rw [hp.xx, hp.yy, hz.zp_sq, mul_one]

end SeressInvol

/-! ### Non-commutation bits -/

/-- `f` and `g` do not commute, as a bit. -/
noncomputable def seressNC (f g : Γ) : Bool :=
  @decide (f * g ≠ g * f) (Classical.propDecidable _)

theorem seressNC_eq_false_iff {f g : Γ} : seressNC f g = false ↔ f * g = g * f := by
  unfold seressNC
  simp

theorem seressNC_eq_true_iff {f g : Γ} : seressNC f g = true ↔ f * g ≠ g * f := by
  unfold seressNC
  simp

theorem seressNC_one (f : Γ) : seressNC f 1 = false :=
  seressNC_eq_false_iff.mpr (by rw [mul_one, one_mul])

theorem seressNC_one_left (f : Γ) : seressNC 1 f = false :=
  seressNC_eq_false_iff.mpr (by rw [mul_one, one_mul])

theorem seressNC_self (f : Γ) : seressNC f f = false :=
  seressNC_eq_false_iff.mpr rfl

/-- All commutators of elements of `S` lie in `{1, z}`. -/
def SeressCommZ (z : Γ) (S : Subgroup Γ) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, f * g = g * f ∨ f * g = z * (g * f)

theorem SeressCommZ.mono {S T : Subgroup Γ} (h : SeressCommZ z S) (hTS : T ≤ S) :
    SeressCommZ z T :=
  fun f hf g hg => h f (hTS hf) g (hTS hg)

theorem IsSeressES2.commZ {S : Subgroup Γ} (hS : IsSeressES2 z S) : SeressCommZ z S :=
  hS.comm

theorem seressZComm_of_mem {S : Subgroup Γ} (hS : SeressCommZ z S) {f g : Γ} (hf : f ∈ S)
    (hg : g ∈ S) : SeressZComm z f g (seressNC f g) := by
  by_cases h' : f * g = g * f
  · rw [seressNC_eq_false_iff.mpr h']
    exact seressZComm_of_commute h'
  · rw [seressNC_eq_true_iff.mpr h']
    exact (hS f hf g hg).resolve_left h'

theorem seressCent_le (S : Subgroup Γ) (x y : Γ) : seressCent S x y ≤ S :=
  fun _ hf => (mem_seressCent.mp hf).1

theorem card_le_two_of_forall {S : Subgroup Γ} (h : ∀ f ∈ S, f = 1 ∨ f = z) :
    Nat.card S ≤ 2 := by
  have hsub : (S : Set Γ) ⊆ {1, z} := fun f hf => by
    rcases h f hf with rfl | rfl <;> simp
  calc Nat.card S = (S : Set Γ).ncard := rfl
    _ ≤ ({1, z} : Set Γ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

theorem exists_ne_of_two_lt_card {S : Subgroup Γ} (hcard : 2 < Nat.card S) :
    ∃ f ∈ S, f ≠ 1 ∧ f ≠ z := by
  by_contra h
  push Not at h
  have h' : ∀ f ∈ S, f = 1 ∨ f = z := fun f hf => by
    by_cases h1 : f = 1
    · exact Or.inl h1
    · exact Or.inr (h f hf h1)
  have := card_le_two_of_forall h'
  omega

theorem commute_of_mul_eq {a w c g : Γ} (h : a * w = c) (hc : ∀ t, c * t = t * c)
    (hw : g * w = w * g) : a * g = g * a := by
  have ha : a = c * w⁻¹ := by rw [← h]; group
  have hw' : Commute g w⁻¹ := (show Commute g w from hw).inv_right
  rw [ha, mul_assoc, ← hw'.eq, ← mul_assoc, hc, mul_assoc]

namespace SeressInvol

variable (hz : SeressInvol z)
include hz

theorem nc_eq {f g : Γ} {ε : Bool} (h : SeressZComm z f g ε) : seressNC f g = ε := by
  cases ε
  · exact seressNC_eq_false_iff.mpr ((hz.zcomm_iff h).mpr rfl)
  · refine seressNC_eq_true_iff.mpr fun h' => ?_
    exact absurd ((hz.zcomm_iff h).mp h') (by decide)

theorem ne_of_zcomm {a b : Γ} (h : SeressZComm z a b true) : a ≠ 1 ∧ a ≠ z := by
  have hne : a * b ≠ b * a := fun h' => absurd ((hz.zcomm_iff h).mp h') (by decide)
  refine ⟨fun ha => hne (by rw [ha, one_mul, mul_one]), fun ha => hne ?_⟩
  rw [ha]
  exact hz.central b

theorem mul_z_mul (f g : Γ) : f * (z * g) = z * (f * g) := by
  rw [← mul_assoc, ← hz.central f, mul_assoc]

theorem sq_mul_of_zcomm {a b : Γ} (h : SeressZComm z a b true) :
    a * b * (a * b) = z * (a * a * (b * b)) := by
  have hba : b * a = z * (a * b) := hz.zcomm_symm h
  calc a * b * (a * b) = a * (b * a) * b := by group
    _ = a * (z * (a * b)) * b := by rw [hba]
    _ = z * (a * a * (b * b)) := by rw [hz.mul_z_mul]; group

theorem zcomm_mul_right_self {a b : Γ} (h : SeressZComm z a b true) :
    SeressZComm z a (a * b) true := by
  have h1 := hz.zcomm_mul_left (seressZComm_of_commute (rfl : a * a = a * a))
    (hz.zcomm_symm h)
  rw [Bool.false_xor] at h1
  exact hz.zcomm_symm h1

/-- **Decomposition** `f = c · x^i y^j` with `c` centralizing the pair, where `i`, `j` record
the non-commutation of `f` with `y` and with `x`. -/
theorem decomp {S : Subgroup Γ} (hS : SeressCommZ z S) {x y : Γ} {q : Bool} (hx : x ∈ S)
    (hy : y ∈ S) (hp : SeressPair z x y q) {f : Γ} (hf : f ∈ S) :
    f * (seressPw x y (seressNC f y) (seressNC f x))⁻¹ ∈ seressCent S x y := by
  have hwx := hz.pw_zcomm_x hp (seressNC f y) (seressNC f x)
  have hwy := hz.pw_zcomm_y hp (seressNC f y) (seressNC f x)
  have hcx := hz.zcomm_mul_left (seressZComm_of_mem hS hf hx) (hz.zcomm_inv_left hwx)
  have hcy := hz.zcomm_mul_left (seressZComm_of_mem hS hf hy) (hz.zcomm_inv_left hwy)
  rw [Bool.xor_self] at hcx hcy
  refine mem_seressCent.mpr ⟨S.mul_mem hf (S.inv_mem (seressPw_mem hx hy _ _)), ?_, ?_⟩
  · exact ((hz.zcomm_iff hcx).mpr rfl).symm
  · exact ((hz.zcomm_iff hcy).mpr rfl).symm

theorem nc_mul_pw {S : Subgroup Γ} {x y : Γ} {q : Bool} (hp : SeressPair z x y q) {c : Γ}
    (hc : c ∈ seressCent S x y) (i j : Bool) :
    seressNC (c * seressPw x y i j) y = i ∧ seressNC (c * seressPw x y i j) x = j := by
  obtain ⟨-, hcx, hcy⟩ := mem_seressCent.mp hc
  have h1 := hz.zcomm_mul_left (seressZComm_of_commute hcy.symm) (hz.pw_zcomm_y hp i j)
  have h2 := hz.zcomm_mul_left (seressZComm_of_commute hcx.symm) (hz.pw_zcomm_x hp i j)
  rw [Bool.false_xor] at h1 h2
  exact ⟨hz.nc_eq h1, hz.nc_eq h2⟩

/-- **The centralizer of a pair has index 4.** -/
theorem card_eq {S : Subgroup Γ} (hS : SeressCommZ z S) {x y : Γ} {q : Bool} (hx : x ∈ S)
    (hy : y ∈ S) (hp : SeressPair z x y q) :
    Nat.card S = 4 * Nat.card (seressCent S x y) := by
  let e : S ≃ seressCent S x y × Bool × Bool :=
    { toFun := fun f => (⟨f.1 * (seressPw x y (seressNC f.1 y) (seressNC f.1 x))⁻¹,
          hz.decomp hS hx hy hp f.2⟩, seressNC f.1 y, seressNC f.1 x)
      invFun := fun c => ⟨c.1.1 * seressPw x y c.2.1 c.2.2,
          S.mul_mem (mem_seressCent.mp c.1.2).1 (seressPw_mem hx hy _ _)⟩
      left_inv := fun f => Subtype.ext (by simp)
      right_inv := fun c => by
        obtain ⟨⟨c, hc⟩, i, j⟩ := c
        obtain ⟨h1, h2⟩ := hz.nc_mul_pw hp hc i j
        refine Prod.ext (Subtype.ext ?_) (Prod.ext h1 h2)
        dsimp only
        rw [h1, h2, mul_inv_cancel_right] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]
  ring

theorem es2_cent {S : Subgroup Γ} (hS : IsSeressES2 z S) {x y : Γ} {q : Bool} (hx : x ∈ S)
    (hy : y ∈ S) (hp : SeressPair z x y q) : IsSeressES2 z (seressCent S x y) where
  z_mem := mem_seressCent.mpr ⟨hS.z_mem, (hz.central x).symm, (hz.central y).symm⟩
  sq f hf := hS.sq f (mem_seressCent.mp hf).1
  comm f hf g hg := hS.comm f (mem_seressCent.mp hf).1 g (mem_seressCent.mp hg).1
  center f hf hcomm := by
    obtain ⟨hfS, hxf, hyf⟩ := mem_seressCent.mp hf
    refine hS.center f hfS fun g hg => ?_
    have hc := hz.decomp hS.commZ hx hy hp hg
    set w := seressPw x y (seressNC g y) (seressNC g x)
    have hfw : w * f = f * w := hz.pw_commute hxf hyf _ _
    have hcf := hcomm _ hc
    calc f * g = f * (g * w⁻¹) * w := by group
      _ = g * w⁻¹ * f * w := by rw [hcf]
      _ = g * w⁻¹ * (f * w) := by group
      _ = g * w⁻¹ * (w * f) := by rw [hfw]
      _ = g * f := by group

theorem forall_of_card_eq_two {S : Subgroup Γ} (hzS : z ∈ S) (hcard : Nat.card S = 2) :
    ∀ f ∈ S, f = 1 ∨ f = z := by
  have hncard : (S : Set Γ).ncard = 2 := hcard
  have hfin : (S : Set Γ).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hsub : ({1, z} : Set Γ) ⊆ S := by
    intro f hf
    rcases hf with rfl | rfl
    · exact S.one_mem
    · exact hzS
  have heq : ({1, z} : Set Γ) = S :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hz.ne_one.symm, hncard]) hfin
  intro f hf
  have : f ∈ ({1, z} : Set Γ) := heq ▸ hf
  simpa using this

omit hz in
theorem exists_noncomm {S : Subgroup Γ} (hS : IsSeressES2 z S) {f : Γ} (hf : f ∈ S)
    (h1 : f ≠ 1) (h2 : f ≠ z) : ∃ g ∈ S, SeressZComm z f g true := by
  by_contra h
  push Not at h
  have hc : ∀ g ∈ S, f * g = g * f := fun g hg =>
    (hS.comm f hf g hg).resolve_right fun h' => h g hg h'
  rcases hS.center f hf hc with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- A pair, of either type, in a group of order `> 2`. -/
theorem exists_pair {S : Subgroup Γ} (hS : IsSeressES2 z S) (hcard : 2 < Nat.card S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ q, SeressPair z x y q := by
  obtain ⟨x, hx, h1, h2⟩ := exists_ne_of_two_lt_card hcard
  obtain ⟨y, hy, hxy⟩ := exists_noncomm hS hx h1 h2
  rcases hS.sq x hx with hxx | hxx <;> rcases hS.sq y hy with hyy | hyy
  · exact ⟨x, hx, y, hy, false, hxy, hxx, hyy⟩
  · refine ⟨x, hx, x * y, S.mul_mem hx hy, false, hz.zcomm_mul_right_self hxy, hxx, ?_⟩
    show x * y * (x * y) = 1
    rw [hz.sq_mul_of_zcomm hxy, hxx, hyy, one_mul, hz.sq]
  · have hyx := hz.zcomm_symm hxy
    refine ⟨y, hy, y * x, S.mul_mem hy hx, false, hz.zcomm_mul_right_self hyx, hyy, ?_⟩
    show y * x * (y * x) = 1
    rw [hz.sq_mul_of_zcomm hyx, hxx, hyy, one_mul, hz.sq]
  · exact ⟨x, hx, y, hy, true, hxy, hxx, hyy⟩

/-- **A hyperbolic pair** in a group of order `> 8` (a singular vector of the quadratic form
`x ↦ x²` on `S/{1, z}` exists in dimension `≥ 4`). -/
theorem exists_hyp_pair {S : Subgroup Γ} (hS : IsSeressES2 z S) (hcard : 8 < Nat.card S) :
    ∃ x ∈ S, ∃ y ∈ S, SeressPair z x y false := by
  obtain ⟨s, hs, hs1, hsz, hss⟩ : ∃ s ∈ S, s ≠ 1 ∧ s ≠ z ∧ s * s = 1 := by
    obtain ⟨x, hx, h1, h2⟩ := exists_ne_of_two_lt_card (show 2 < Nat.card S by omega)
    obtain ⟨y, hy, hxy⟩ := exists_noncomm hS hx h1 h2
    obtain ⟨hy1, hyz⟩ := hz.ne_of_zcomm (hz.zcomm_symm hxy)
    rcases hS.sq x hx with hxx | hxx
    · exact ⟨x, hx, h1, h2, hxx⟩
    rcases hS.sq y hy with hyy | hyy
    · exact ⟨y, hy, hy1, hyz, hyy⟩
    have hp : SeressPair z x y true := ⟨hxy, hxx, hyy⟩
    have hc := hz.card_eq hS.commZ hx hy hp
    obtain ⟨w, hw, hw1, hwz⟩ :=
      exists_ne_of_two_lt_card (S := seressCent S x y) (z := z) (by omega)
    obtain ⟨hwS, hxw, hyw⟩ := mem_seressCent.mp hw
    rcases hS.sq w hwS with hww | hww
    · exact ⟨w, hwS, hw1, hwz, hww⟩
    have hxy' : x * y ≠ y * x := fun h' => absurd ((hz.zcomm_iff hxy).mp h') (by decide)
    refine ⟨x * w, S.mul_mem hx hwS, fun h => hxy' ?_, fun h => hxy' ?_, ?_⟩
    · exact commute_of_mul_eq h (fun t => by rw [one_mul, mul_one]) hyw
    · exact commute_of_mul_eq h hz.central hyw
    · calc x * w * (x * w) = x * (w * x) * w := by group
        _ = x * (x * w) * w := by rw [hxw]
        _ = x * x * (w * w) := by group
        _ = 1 := by rw [hxx, hww, hz.sq]
  obtain ⟨t, ht, hst⟩ := exists_noncomm hS hs hs1 hsz
  rcases hS.sq t ht with htt | htt
  · exact ⟨s, hs, t, ht, hst, hss, htt⟩
  · refine ⟨s, hs, s * t, S.mul_mem hs ht, hz.zcomm_mul_right_self hst, hss, ?_⟩
    show s * t * (s * t) = 1
    rw [hz.sq_mul_of_zcomm hst, hss, htt, one_mul, hz.sq]

end SeressInvol

/-! ### Chains of pairs -/

/-- **A chain of pairs** `(x₀, y₀), (x₁, y₁), …` in `S`: each pair lies in the centralizer of
the previous ones, and the centralizer of all of them is `{1, z}`. -/
def SeressPairChain (z : Γ) : Subgroup Γ → List (Γ × Γ × Bool) → Prop
  | S, [] => ∀ f ∈ S, f = 1 ∨ f = z
  | S, t :: L => t.1 ∈ S ∧ t.2.1 ∈ S ∧ SeressPair z t.1 t.2.1 t.2.2 ∧
      SeressPairChain z (seressCent S t.1 t.2.1) L

/-- The chain points `x₀, y₀, x₁, y₁, …` (and `1` beyond the end). -/
def seressChainPt : List (Γ × Γ × Bool) → ℕ → Γ
  | [], _ => 1
  | t :: _, 0 => t.1
  | t :: _, 1 => t.2.1
  | _ :: L, k + 2 => seressChainPt L k

/-- The signature of `f`: for each pair, non-commutation with `x` and with `y`. -/
noncomputable def seressSig (L : List (Γ × Γ × Bool)) (f : Γ) : List (Bool × Bool) :=
  L.map fun t => (seressNC f t.1, seressNC f t.2.1)

theorem seressSig_length (L : List (Γ × Γ × Bool)) (f : Γ) : (seressSig L f).length = L.length :=
  List.length_map _

theorem seressSigBit_seressSig (L : List (Γ × Γ × Bool)) (f : Γ) (l : ℕ) :
    seressSigBit (seressSig L f) l = seressNC f (seressChainPt L l) := by
  induction L generalizing l with
  | nil => simp [seressSig, seressSigBit, seressChainPt, seressNC_one]
  | cons t L ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => exact ih k

namespace SeressInvol

variable (hz : SeressInvol z)
include hz

theorem chain_exists : ∀ (n : ℕ) (S : Subgroup Γ), IsSeressES2 z S →
    Nat.card S = 2 * 4 ^ (n + 1) → ∃ (L : List (Γ × Γ × Bool)) (q : Bool),
      L.map (fun t => t.2.2) = List.replicate n false ++ [q] ∧ SeressPairChain z S L
  | 0, S, hS, hcard => by
    obtain ⟨x, hx, y, hy, q, hp⟩ := hz.exists_pair hS (by rw [hcard]; norm_num)
    refine ⟨[(x, y, q)], q, rfl, hx, hy, hp, ?_⟩
    have hc := hz.card_eq hS.commZ hx hy hp
    have h2 : Nat.card (seressCent S x y) = 2 := by
      rw [hcard] at hc
      norm_num at hc
      omega
    exact hz.forall_of_card_eq_two (hz.es2_cent hS hx hy hp).z_mem h2
  | n + 1, S, hS, hcard => by
    have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 4 ^ (n + 1 + 1) = 16 * 4 ^ n := by ring
    obtain ⟨x, hx, y, hy, hp⟩ := hz.exists_hyp_pair hS (by rw [hcard, hpow]; omega)
    have hc := hz.card_eq hS.commZ hx hy hp
    have hpow' : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    obtain ⟨L, q, hLq, hL⟩ := chain_exists n (seressCent S x y) (hz.es2_cent hS hx hy hp)
      (by rw [hcard, hpow] at hc; rw [hpow']; omega)
    exact ⟨(x, y, false) :: L, q, by simp [hLq, List.replicate_succ], hx, hy, hp, hL⟩

end SeressInvol

namespace SeressPairChain

theorem mem {S : Subgroup Γ} {L : List (Γ × Γ × Bool)} (hL : SeressPairChain z S L) :
    ∀ t ∈ L, t.1 ∈ S ∧ t.2.1 ∈ S := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    obtain ⟨hx, hy, -, hL'⟩ := hL
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨hx, hy⟩
    · obtain ⟨h1, h2⟩ := ih hL' t' ht'
      exact ⟨seressCent_le _ _ _ h1, seressCent_le _ _ _ h2⟩

theorem pt_mem {S : Subgroup Γ} {L : List (Γ × Γ × Bool)} (hL : SeressPairChain z S L) :
    ∀ k < 2 * L.length, seressChainPt L k ∈ S := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    obtain ⟨hx, hy, -, hL'⟩ := hL
    intro k hk
    match k with
    | 0 => exact hx
    | 1 => exact hy
    | k + 2 =>
      simp only [List.length_cons] at hk
      exact seressCent_le _ _ _ (ih hL' k (by omega))

theorem pt_ne {S : Subgroup Γ} {L : List (Γ × Γ × Bool)} (hz : SeressInvol z)
    (hL : SeressPairChain z S L) :
    ∀ k < 2 * L.length, seressChainPt L k ≠ 1 ∧ seressChainPt L k ≠ z := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    obtain ⟨-, -, hp, hL'⟩ := hL
    intro k hk
    match k with
    | 0 => exact hz.ne_of_zcomm hp.xy
    | 1 => exact hz.ne_of_zcomm (hz.zcomm_symm hp.xy)
    | k + 2 =>
      simp only [List.length_cons] at hk
      exact ih hL' k (by omega)

theorem sig_one {L : List (Γ × Γ × Bool)} :
    seressSig L (1 : Γ) = List.replicate L.length (false, false) := by
  simp [seressSig, seressNC_one_left]

theorem sig_pt {S : Subgroup Γ} {L : List (Γ × Γ × Bool)} (hz : SeressInvol z)
    (hL : SeressPairChain z S L) :
    ∀ k < 2 * L.length, seressSig L (seressChainPt L k) = seressSigPt L.length k := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    obtain ⟨hx, hy, hp, hL'⟩ := hL
    have hcomm : ∀ t' ∈ L, ∀ b ∈ ({t.1, t.2.1} : Set Γ),
        seressNC b t'.1 = false ∧ seressNC b t'.2.1 = false := by
      intro t' ht' b hb
      obtain ⟨h1, h2⟩ := hL'.mem t' ht'
      obtain ⟨-, h1x, h1y⟩ := mem_seressCent.mp h1
      obtain ⟨-, h2x, h2y⟩ := mem_seressCent.mp h2
      rcases hb with rfl | rfl
      · exact ⟨seressNC_eq_false_iff.mpr h1x, seressNC_eq_false_iff.mpr h2x⟩
      · exact ⟨seressNC_eq_false_iff.mpr h1y, seressNC_eq_false_iff.mpr h2y⟩
    intro k hk
    match k with
    | 0 =>
      simp only [seressSig, seressChainPt, List.map_cons, seressSigPt, List.length_cons]
      rw [seressNC_self, hz.nc_eq hp.xy]
      congr 1
      rw [List.map_congr_left (g := fun _ => (false, false)) fun t' ht' => by
        rw [(hcomm t' ht' t.1 (by simp)).1, (hcomm t' ht' t.1 (by simp)).2]]
      simp
    | 1 =>
      simp only [seressSig, seressChainPt, List.map_cons, seressSigPt, List.length_cons]
      rw [seressNC_self, hz.nc_eq (hz.zcomm_symm hp.xy)]
      congr 1
      rw [List.map_congr_left (g := fun _ => (false, false)) fun t' ht' => by
        rw [(hcomm t' ht' t.2.1 (by simp)).1, (hcomm t' ht' t.2.1 (by simp)).2]]
      simp
    | k + 2 =>
      simp only [List.length_cons] at hk
      have hb := hL'.pt_mem k (by omega)
      obtain ⟨-, hbx, hby⟩ := mem_seressCent.mp hb
      have := ih hL' k (by omega)
      simp only [seressSig, seressChainPt, List.map_cons, seressSigPt, List.length_cons] at this ⊢
      rw [seressNC_eq_false_iff.mpr hbx.symm, seressNC_eq_false_iff.mpr hby.symm, this]

end SeressPairChain

theorem seressSigBit_replicate (n l : ℕ) :
    seressSigBit (List.replicate n (false, false)) l = false := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => exact ih k

theorem seressNC_mul_of_commute {f w b : Γ} (hw : w * b = b * w) :
    seressNC (f * w) b = seressNC f b := by
  have h : f * w * b = b * (f * w) ↔ f * b = b * f := by
    rw [mul_assoc, hw, ← mul_assoc, ← mul_assoc, mul_left_inj]
  rw [Bool.eq_iff_iff, seressNC_eq_true_iff, seressNC_eq_true_iff, ne_eq, ne_eq, h]

theorem seress_forall_pt {L : List (Γ × Γ × Bool)} {P : Γ → Prop}
    (h : ∀ k < 2 * L.length, P (seressChainPt L k)) : ∀ t ∈ L, P t.1 ∧ P t.2.1 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨h 0 (by simp), h 1 (by simp; omega)⟩
    · exact ih (fun k hk => h (k + 2) (by simp; omega)) t' ht'

/-- The `k`-th chain set: elements of `S` outside `{1, z}` with the square of chain point `k`
and the same commutation as chain point `k` with the earlier chain points. -/
def seressChainSet (z : Γ) (S : Subgroup Γ) (L : List (Γ × Γ × Bool)) (k : ℕ) : Set Γ :=
  {f | f ∈ S ∧ f ≠ 1 ∧ f ≠ z ∧ f * f = seressChainPt L k * seressChainPt L k ∧
    ∀ l < k, (f * seressChainPt L l = seressChainPt L l * f ↔
      seressChainPt L k * seressChainPt L l = seressChainPt L l * seressChainPt L k)}

namespace SeressPairChain

variable {S : Subgroup Γ} {L : List (Γ × Γ × Bool)}

theorem sig_mul_pw_inv (hz : SeressInvol z) {x y : Γ}
    (hL : SeressPairChain z (seressCent S x y) L) (f : Γ) (i j : Bool) :
    seressSig L (f * (seressPw x y i j)⁻¹) = seressSig L f := by
  unfold seressSig
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨h1, h2⟩ := hL.mem t ht
  obtain ⟨-, h1x, h1y⟩ := mem_seressCent.mp h1
  obtain ⟨-, h2x, h2y⟩ := mem_seressCent.mp h2
  have hw1 : Commute (seressPw x y i j) t.1 := hz.pw_commute h1x h1y i j
  have hw2 : Commute (seressPw x y i j) t.2.1 := hz.pw_commute h2x h2y i j
  rw [seressNC_mul_of_commute hw1.inv_left.eq, seressNC_mul_of_commute hw2.inv_left.eq]

/-- **Squares are determined by signatures**: `f² = z^{Q(sig f)}`. -/
theorem sq_eq (hz : SeressInvol z) (hS : SeressCommZ z S) (hL : SeressPairChain z S L) :
    ∀ f ∈ S, f * f = seressZp z (seressQ (L.map fun t => t.2.2) (seressSig L f)) := by
  induction L generalizing S with
  | nil =>
    intro f hf
    rcases hL f hf with rfl | rfl
    · simp [seressQ, seressZp]
    · simpa [seressQ, seressZp] using hz.sq
  | cons t L ih =>
    obtain ⟨hx, hy, hp, hL'⟩ := hL
    intro f hf
    set w := seressPw t.1 t.2.1 (seressNC f t.2.1) (seressNC f t.1) with hw
    have hc := hz.decomp hS hx hy hp hf
    obtain ⟨-, hcx, hcy⟩ := mem_seressCent.mp hc
    have ih' := ih (hS.mono (seressCent_le _ _ _)) hL' _ hc
    rw [sig_mul_pw_inv hz hL'] at ih'
    have hcw : w * (f * w⁻¹) = f * w⁻¹ * w := hz.pw_commute hcx hcy _ _
    calc f * f = f * w⁻¹ * (w * (f * w⁻¹)) * w := by group
      _ = f * w⁻¹ * (f * w⁻¹) * (w * w) := by rw [hcw]; group
      _ = seressZp z (seressQ (L.map fun t => t.2.2) (seressSig L f) ^^
            seressQp t.2.2 (seressNC f t.2.1) (seressNC f t.1)) := by
          rw [ih', hz.pw_sq hp, hz.zp_mul]
      _ = _ := by
          rw [Bool.xor_comm]
          rfl

/-- **A signature determines the element up to `z`.** -/
theorem eq_of_sig_eq (hz : SeressInvol z) (hS : SeressCommZ z S) (hL : SeressPairChain z S L) :
    ∀ f ∈ S, ∀ g ∈ S, seressSig L f = seressSig L g → g = f ∨ g = z * f := by
  induction L generalizing S with
  | nil =>
    intro f hf g hg _
    rcases hL f hf with hf' | hf' <;> rcases hL g hg with hg' | hg' <;> rw [hf', hg']
    · exact Or.inl rfl
    · exact Or.inr (mul_one z).symm
    · exact Or.inr hz.sq.symm
    · exact Or.inl rfl
  | cons t L ih =>
    obtain ⟨hx, hy, hp, hL'⟩ := hL
    intro f hf g hg hfg
    simp only [seressSig, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hfg
    obtain ⟨⟨hjx, hiy⟩, hrest⟩ := hfg
    set wf := seressPw t.1 t.2.1 (seressNC f t.2.1) (seressNC f t.1)
    have hwg : seressPw t.1 t.2.1 (seressNC g t.2.1) (seressNC g t.1) = wf := by
      rw [← hjx, ← hiy]
    have hcf := hz.decomp hS hx hy hp hf
    have hcg := hz.decomp hS hx hy hp hg
    rw [hwg] at hcg
    have hsig : seressSig L (f * wf⁻¹) = seressSig L (g * wf⁻¹) := by
      rw [sig_mul_pw_inv hz hL', sig_mul_pw_inv hz hL']
      exact hrest
    rcases ih (hS.mono (seressCent_le _ _ _)) hL' _ hcf _ hcg hsig with h | h
    · left
      calc g = g * wf⁻¹ * wf := by group
        _ = f * wf⁻¹ * wf := by rw [h]
        _ = f := by group
    · right
      calc g = g * wf⁻¹ * wf := by group
        _ = z * (f * wf⁻¹) * wf := by rw [h]
        _ = z * f := by group

/-- An element of `S` commuting with all chain points is `1` or `z`. -/
theorem eq_of_commute (hz : SeressInvol z) (hS : SeressCommZ z S) (hL : SeressPairChain z S L)
    {f : Γ} (hf : f ∈ S)
    (h : ∀ k < 2 * L.length, f * seressChainPt L k = seressChainPt L k * f) :
    f = 1 ∨ f = z := by
  have hsig : seressSig L 1 = seressSig L f := by
    unfold seressSig
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨h1, h2⟩ := seress_forall_pt (P := fun b => f * b = b * f) h t ht
    rw [seressNC_eq_false_iff.mpr h1, seressNC_eq_false_iff.mpr h2, seressNC_one_left,
      seressNC_one_left]
  rcases hL.eq_of_sig_eq hz hS 1 S.one_mem f hf hsig with h' | h'
  · exact Or.inl h'
  · exact Or.inr (h'.trans (mul_one z))

/-- **The chain points generate `S`** (together with `z`). -/
theorem le_closure (hz : SeressInvol z) (hS : SeressCommZ z S) (hL : SeressPairChain z S L) :
    S ≤ Subgroup.closure (insert z {g | ∃ k < 2 * L.length, g = seressChainPt L k}) := by
  induction L generalizing S with
  | nil =>
    intro f hf
    rcases hL f hf with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
  | cons t L ih =>
    obtain ⟨hx, hy, hp, hL'⟩ := hL
    intro f hf
    set T := Subgroup.closure
      (insert z {g | ∃ k < 2 * (t :: L).length, g = seressChainPt (t :: L) k})
    have hmono : Subgroup.closure (insert z {g | ∃ k < 2 * L.length, g = seressChainPt L k})
        ≤ T := by
      refine Subgroup.closure_mono (Set.insert_subset_insert ?_)
      rintro g ⟨k, hk, rfl⟩
      exact ⟨k + 2, by simp; omega, rfl⟩
    have hxT : t.1 ∈ T :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨0, by simp, rfl⟩)
    have hyT : t.2.1 ∈ T :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨1, by simp; omega, rfl⟩)
    have hc := hmono (ih (hS.mono (seressCent_le _ _ _)) hL' (hz.decomp hS hx hy hp hf))
    have hw := seressPw_mem hxT hyT (seressNC f t.2.1) (seressNC f t.1)
    have := T.mul_mem hc hw
    rwa [inv_mul_cancel_right] at this

/-- **Counting the `k`-th chain set on signatures**: at most `2 |Tₖ|` elements. -/
theorem card_chainSet_le [Finite Γ] (hz : SeressInvol z) (hS : SeressCommZ z S)
    (hL : SeressPairChain z S L) (k : ℕ) (hk : k < 2 * L.length) :
    Nat.card (seressChainSet z S L k) ≤ 2 * seressChainCount (L.map fun t => t.2.2) k := by
  classical
  set C := seressChainSet z S L k
  set qs := L.map fun t => t.2.2
  have hqs : qs.length = L.length := List.length_map _
  have hb := hL.pt_mem k hk
  have hsigb := hL.sig_pt hz k hk
  set t : Finset (List (Bool × Bool)) :=
    ((seressAllSigs qs.length).filter (seressChainCond qs k)).toFinset
  have hmaps : ∀ f ∈ (Set.toFinite C).toFinset, seressSig L f ∈ t := by
    intro f hf
    rw [Set.Finite.mem_toFinset] at hf
    obtain ⟨hfS, hf1, hfz, hff, hcomm⟩ := hf
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_seressAllSigs (by rw [seressSig_length, hqs]), ?_⟩
    simp only [seressChainCond, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0
      have hc : ∀ k' < 2 * L.length,
          f * seressChainPt L k' = seressChainPt L k' * f := by
        intro k' _
        have := seressSigBit_seressSig L f k'
        rw [h0, seressSigBit_replicate] at this
        exact seressNC_eq_false_iff.mp this.symm
      rcases hL.eq_of_commute hz hS hfS hc with h | h
      · exact hf1 h
      · exact hfz h
    · have h1 := hL.sq_eq hz hS f hfS
      have h2 := hL.sq_eq hz hS _ hb
      rw [hsigb] at h2
      rw [hqs]
      exact hz.zp_inj (h1.symm.trans (hff.trans h2))
    · intro l hl
      rw [seressSigBit_seressSig, hqs, ← hsigb, seressSigBit_seressSig, Bool.eq_iff_iff,
        seressNC_eq_true_iff, seressNC_eq_true_iff, ne_eq, ne_eq, hcomm l hl]
  have hfib : ∀ c ∈ t,
      ((Set.toFinite C).toFinset.filter fun f => seressSig L f = c).card ≤ 2 := by
    intro c _
    by_cases hne : ((Set.toFinite C).toFinset.filter fun f => seressSig L f = c).Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf₀
      calc _ ≤ ({f₀, z * f₀} : Finset Γ).card := by
            refine Finset.card_le_card fun g hg => ?_
            rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hg
            rcases hL.eq_of_sig_eq hz hS f₀ hf₀.1.1 g hg.1.1 (hf₀.2.trans hg.2.symm) with
              h | h
            · simp [h]
            · simp [h]
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc Nat.card C = (Set.toFinite C).toFinset.card := Nat.card_eq_card_finite_toFinset _
    _ ≤ 2 * t.card := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
    _ ≤ 2 * seressChainCount qs k := by
        gcongr
        exact (List.toFinset_card_le _).trans
          (by rw [seressChainCount, List.countP_eq_length_filter])

/-- **The order of a subgroup of the normalizer**, by the stabilizer chain along the chain
points: `|N| ≤ (∏ₖ 2 |Tₖ|) · |{g ∈ N : g centralizes every chain point}|`. -/
theorem card_normalizer_le [Finite Γ] (hz : SeressInvol z) (hS : IsSeressES2 z S)
    (hL : SeressPairChain z S L) (N : Subgroup Γ) (hN : N ≤ Subgroup.normalizer (S : Set Γ)) :
    Nat.card N ≤ (∏ k ∈ Finset.range (2 * L.length),
        2 * seressChainCount (L.map fun t => t.2.2) k) *
      Nat.card {g : Γ // g ∈ N ∧ ∀ l < 2 * L.length,
        g * seressChainPt L l * g⁻¹ = seressChainPt L l} := by
  refine (seress_card_le_conj_chain N (seressChainPt L) (seressChainSet z S L) (2 * L.length)
    ?_).trans ?_
  · intro k hk g hg hfix
    have hgN := Subgroup.mem_normalizer_iff.mp (hN hg)
    have hb := hL.pt_mem k hk
    obtain ⟨hb1, hbz⟩ := hL.pt_ne hz k hk
    set b := seressChainPt L k
    refine ⟨(hgN b).mp hb, fun h => hb1 ?_, fun h => hbz ?_, ?_, fun l hl => ?_⟩
    · calc b = g⁻¹ * (g * b * g⁻¹) * g := by group
        _ = 1 := by rw [h]; group
    · calc b = g⁻¹ * (g * b * g⁻¹) * g := by group
        _ = g⁻¹ * (z * g) := by rw [h, mul_assoc]
        _ = z := by rw [hz.central g]; group
    · have hc : g * (b * b) = b * b * g := by
        rcases hS.sq b hb with h | h
        · rw [h, mul_one, one_mul]
        · rw [h]; exact (hz.central g).symm
      calc g * b * g⁻¹ * (g * b * g⁻¹) = g * (b * b) * g⁻¹ := by group
        _ = b * b := by rw [hc]; group
    · have hfl := hfix l hl
      set c := seressChainPt L l
      have e1 : g * b * g⁻¹ * c = g * (b * c) * g⁻¹ := by
        conv_lhs => rw [← hfl]
        group
      have e2 : c * (g * b * g⁻¹) = g * (c * b) * g⁻¹ := by
        conv_lhs => rw [← hfl]
        group
      rw [e1, e2]
      exact ⟨fun h => mul_left_cancel (mul_right_cancel h), fun h => by rw [h]⟩
  · refine Nat.mul_le_mul_right _ (Finset.prod_le_prod fun k hk => ?_)
    exact hL.card_chainSet_le hz hS.commZ k (Finset.mem_range.mp hk)

end SeressPairChain

end Group

end ShortestVectorLIP.HM16
