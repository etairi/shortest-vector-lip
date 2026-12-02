import ShortestVectorLIP.Algorithm.SW19.Basic

/-!
# [SW19]: specifications of the procedures, the open recursion, and the toolkit (M9, F0)

The frozen interface of milestone M9 ("specs first"). Every later stage implements a signature
stated here and proves the corresponding `…Spec`; each `…Spec` is satisfiable
(`Algorithm/SW19/SpecSat.lean`).

## Procedures (stages F4–F7)

Each procedure of [SW19] is one recursion level, a function of the procedures it calls:

| Procedure | signature | calls | specification |
|---|---|---|---|
| CL_Point (Lemma 3) | `∀ N, PointFn N` | — | `PointSpec` |
| CL_Match, diagonal (Lemma 5) | `∀ n, PointFn (n+n) → DiagFn n → DiagFn n` | point, itself | `DiagStepSpec` |
| CL_Int (Lemma 8) | `∀ N, DiagFn N → IntFn N` | diag (over `Fin (N+N)`) | `IntStepSpec` |
| CL_Hyper (Lemma 12) | `∀ N, IntFn N → HyperFn N → HyperFn N` | int, itself | `HyperStepSpec` |
| CL_Set (Lemma 15) | `∀ N, IntFn N → HyperFn N → SetFn N → SetFn N` | int, hyper, itself | `SetStepSpec` |
| CL_Object (Thm. 17) | `∀ N, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N` | point, int, set, itself | `ObjStepSpec` |

A specification assumes `IsCL` for the procedures called below (unrestricted) and for the
procedure itself on the instances of smaller measure `μ < m`, and concludes `IsCL` on the instances
with `μ ≤ m`. The measure `μ` is chosen by the stage (plan, D7: the potentials, or a lexicographic
encoding of them) and must be isomorphism invariant on valid instances (`MeasureInv`). The
recursion is tied by well-founded recursion on the measure, procedure by procedure
(`Algorithm/SW19/Knot.lean`, `exists_oracle_of_specs`), and by fuel for the word RAM.

## Open recursion (plan, D2)

`Req` has one case per procedure; each carries its ground set (`n + n` for the diagonal
matching, which CL_Int calls on the doubled ground set), so the answers are `Ans := Σ M, LCoset M`,
read back by `Ans.get`. `pointFn g N`, …, `objFn g N` are the procedures induced by a recursion
`g : Req → Ans`, and `assemble` is the one step function `(Req → Ans) → Req → Ans` built from the
six procedures (the step for `GMachine.fuelRec`).

## Toolkit (stage F1) and canonical keys (stage F2)

Semantic specifications, stated on sets of labelings (`LCoset.carrier`):

* `MergeSpec`: the smallest labeling coset containing given ones ([SW19, Prelim. 4]);
* `BranchesSpec`: the decomposition of `Δρ` into the branches `ρ δᵢ Ψ` of the transitive cases
  (Lemmas 5, 12, 15), where `Ψ^Can = Stab_{Δ^Can}(B)` for a set of labels `B = A₁^Can`; two
  labelings `ℓ, ℓ'` of `Δρ` lie in the same branch iff `ℓ⁻¹(B) = ℓ'⁻¹(B)` (SW19's left cosets
  `δᵢΨ` are Lean's right cosets `Ψ * δᵢ`, and a branch is `{ψ * δᵢ * ρ}`);
* `HalfSpec`: a canonical half `A₁^Can ⊆ A^Can` with `|A₁^Can| = ⌊|A|/2⌋`;
* `MinOrbitSpec`: a canonically chosen orbit of `Δ` in `A` (SW19 takes the orbit with minimal
  image; every proof uses only that the choice is canonical, plan §6, E9);
* `LiftLabelSpec`: `Label(S)↑V = {γ | γ(S) = {0, …, |S| - 1}}`;
* `LiftRestrSpec`: `{γ | γ|_B ∈ Θτ|_B}` for `Θ ≤ Stab(B)` (the cosets `Γᵢ` of Lemma 15);
* `RestrEqTestSpec`: a decision procedure for `RestrEq`;
* `DoubleSpec`: Lemma 8's labeling coset `Δ_Uρ_U` of `U = V ⊔ Ṽ` (`PermGroup.sumPerm`);
* `CosetKeySpec`: a key of a labeling coset, equal exactly for equal sets of labelings;
* `SerSpec`: a serialization of objects, equal exactly for equal encoded objects
  (`HFObj.IsoBy 1`); the order used for all canonical choices is Mathlib's lexicographic order on
  `List ℕ` (plan, D4).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

/-! ### Measures -/

/-- A measure on instances is **isomorphism invariant** on valid instances: related valid pairs
have the same measure. -/
def MeasureInv {N : ℕ} {I : Type*} (emb : I → HFObj N) (Valid : I → LCoset N → Prop)
    (μ : I → LCoset N → ℕ) : Prop :=
  ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Valid x D → Valid y D' →
    HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) → μ x D = μ y D'

/-! ### Signatures of the procedures -/

/-- CL_Point on `Fin N`: `(v, Δρ) ↦ Λ`. -/
abbrev PointFn (N : ℕ) : Type := Fin N → LCoset N → LCoset N

/-- CL_Match on the diagonal, over `Fin (n + n)`: `(A, Δρ) ↦ Λ`. -/
abbrev DiagFn (n : ℕ) : Type := Finset (Fin n) → LCoset (n + n) → LCoset (n + n)

/-- CL_Int on `Fin N`: `(Θτ, Δρ) ↦ Λ`. -/
abbrev IntFn (N : ℕ) : Type := LCoset N → LCoset N → LCoset N

/-- CL_Hyper on `Fin N`: `((K, A), Δρ) ↦ Λ`. -/
abbrev HyperFn (N : ℕ) : Type := HyperInst N → LCoset N → LCoset N

/-- CL_Set on `Fin N`: `((L, A, C), Δρ) ↦ Λ`. -/
abbrev SetFn (N : ℕ) : Type := SetInst N → LCoset N → LCoset N

/-- CL_Object on `Fin N`: `(X, Δρ) ↦ Λ`. -/
abbrev ObjFn (N : ℕ) : Type := HFObj N → LCoset N → LCoset N

/-! ### Specifications of the procedures -/

/-- **Lemma 3** (CL_Point): a canonical labeling function for the pairs `(v, Δρ)` on every ground
set ("`CL_Point(v, Δρ) = Stab_Δ(v) π`"). -/
def PointSpec (point : ∀ N : ℕ, PointFn N) : Prop :=
  ∀ N : ℕ, IsCL pointEmb pointValid (point N)

/-- **Lemma 5** (CL_Match restricted to the diagonal matching), one level: if `pointF` is CL_Point
and `diagF` canonizes the valid instances of measure `< m`, then `diag n pointF diagF` canonizes
the valid instances of measure `≤ m`; the measure is isomorphism invariant. -/
def DiagStepSpec (diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n)
    (μ : ∀ n : ℕ, Finset (Fin n) → LCoset (n + n) → ℕ) : Prop :=
  (∀ n : ℕ, MeasureInv diagEmb diagValid (μ n)) ∧
    ∀ (n : ℕ) (pointF : PointFn (n + n)) (diagF : DiagFn n) (m : ℕ),
      IsCL pointEmb pointValid pointF →
      IsCL diagEmb (fun A D => diagValid A D ∧ μ n A D < m) diagF →
      IsCL diagEmb (fun A D => diagValid A D ∧ μ n A D ≤ m) (diag n pointF diagF)

/-- **Lemma 8** (CL_Int): from a canonical labeling of the diagonal matchings over `Fin (N + N)`,
a canonical labeling of the pairs `(Θτ, Δρ)` ("`CL_Int(Θτ, Δρ) = (Θ ∩ Δ) π`"). -/
def IntStepSpec (int : ∀ N : ℕ, DiagFn N → IntFn N) : Prop :=
  ∀ (N : ℕ) (diagF : DiagFn N), IsCL diagEmb diagValid diagF →
    IsCL intEmb intValid (int N diagF)

/-- **Lemma 12** (CL_Hyper), one level: from CL_Int and a canonical labeling of the valid
hypergraph instances of measure `< m`, a canonical labeling of those of measure `≤ m`. -/
def HyperStepSpec (hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N)
    (μ : ∀ N : ℕ, HyperInst N → LCoset N → ℕ) : Prop :=
  (∀ N : ℕ, MeasureInv hyperEmb hyperValid (μ N)) ∧
    ∀ (N : ℕ) (intF : IntFn N) (hyperF : HyperFn N) (m : ℕ),
      IsCL intEmb intValid intF →
      IsCL hyperEmb (fun x D => hyperValid x D ∧ μ N x D < m) hyperF →
      IsCL hyperEmb (fun x D => hyperValid x D ∧ μ N x D ≤ m) (hyper N intF hyperF)

/-- **Lemma 15** (CL_Set), one level: from CL_Int, CL_Hyper and a canonical labeling of the valid
instances `(L, A, C)` of measure `< m`, a canonical labeling of those of measure `≤ m`. -/
def SetStepSpec (set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N)
    (μ : ∀ N : ℕ, SetInst N → LCoset N → ℕ) : Prop :=
  (∀ N : ℕ, MeasureInv setEmb setValid (μ N)) ∧
    ∀ (N : ℕ) (intF : IntFn N) (hyperF : HyperFn N) (setF : SetFn N) (m : ℕ),
      IsCL intEmb intValid intF → IsCL hyperEmb hyperValid hyperF →
      IsCL setEmb (fun x D => setValid x D ∧ μ N x D < m) setF →
      IsCL setEmb (fun x D => setValid x D ∧ μ N x D ≤ m) (set N intF hyperF setF)

/-- **Theorem 17** (CL_Object), one level: from CL_Point, CL_Int, CL_Set and a canonical labeling
of the objects of measure `< m`, a canonical labeling of the objects of measure `≤ m`. -/
def ObjStepSpec (obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N)
    (μ : ∀ N : ℕ, HFObj N → LCoset N → ℕ) : Prop :=
  (∀ N : ℕ, MeasureInv objEmb objValid (μ N)) ∧
    ∀ (N : ℕ) (pointF : PointFn N) (intF : IntFn N) (setF : SetFn N) (objF : ObjFn N) (m : ℕ),
      IsCL pointEmb pointValid pointF → IsCL intEmb intValid intF → IsCL setEmb setValid setF →
      IsCL objEmb (fun X D => objValid X D ∧ μ N X D < m) objF →
      IsCL objEmb (fun X D => objValid X D ∧ μ N X D ≤ m) (obj N pointF intF setF objF)

/-! ### Requests and answers of the open recursion -/

/-- A request of the recursion: one case per procedure, with its ground set and the allowed
labelings `D`. -/
inductive Req : Type
  /-- CL_Point on `Fin N`. -/
  | point (N : ℕ) (v : Fin N) (D : LCoset N)
  /-- CL_Match on the diagonal over `Fin (n + n)`. -/
  | diag (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n))
  /-- CL_Int on `Fin N`. -/
  | int (N : ℕ) (T D : LCoset N)
  /-- CL_Hyper on `Fin N`. -/
  | hyper (N : ℕ) (x : HyperInst N) (D : LCoset N)
  /-- CL_Set on `Fin N`. -/
  | set (N : ℕ) (x : SetInst N) (D : LCoset N)
  /-- CL_Object on `Fin N`. -/
  | obj (N : ℕ) (X : HFObj N) (D : LCoset N)

/-- The ground set size of a request. -/
def Req.deg : Req → ℕ
  | .point N _ _ => N
  | .diag n _ _ => n + n
  | .int N _ _ => N
  | .hyper N _ _ => N
  | .set N _ _ => N
  | .obj N _ _ => N

/-- An answer: a labeling coset on some ground set. -/
abbrev Ans : Type := Σ M : ℕ, LCoset M

/-- The answer as a labeling coset of `Fin M` (the trivial coset `(1, [])` if the ground set does
not match). -/
def Ans.get (a : Ans) (M : ℕ) : LCoset M :=
  if h : a.1 = M then h ▸ a.2 else (1, [])

@[simp]
theorem Ans.get_mk {M : ℕ} (C : LCoset M) : Ans.get ⟨M, C⟩ M = C := by
  simp [Ans.get]

section Induced

variable (g : Req → Ans)

/-- CL_Point induced by a recursion `g`. -/
def pointFn (N : ℕ) : PointFn N := fun v D => (g (.point N v D)).get N

/-- CL_Match on the diagonal induced by `g`. -/
def diagFn (n : ℕ) : DiagFn n := fun A D => (g (.diag n A D)).get (n + n)

/-- CL_Int induced by `g`. -/
def intFn (N : ℕ) : IntFn N := fun T D => (g (.int N T D)).get N

/-- CL_Hyper induced by `g`. -/
def hyperFn (N : ℕ) : HyperFn N := fun x D => (g (.hyper N x D)).get N

/-- CL_Set induced by `g`. -/
def setFn (N : ℕ) : SetFn N := fun x D => (g (.set N x D)).get N

/-- CL_Object induced by `g`. -/
def objFn (N : ℕ) : ObjFn N := fun X D => (g (.obj N X D)).get N

end Induced

/-- **One step of the whole recursion** (plan, D2), from the six procedures: each request is
answered by its procedure, with the procedures it calls induced by `g`. -/
def assemble (point : ∀ N : ℕ, PointFn N) (diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n)
    (int : ∀ N : ℕ, DiagFn N → IntFn N) (hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N)
    (set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N)
    (obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N) (g : Req → Ans) :
    Req → Ans
  | .point N v D => ⟨N, point N v D⟩
  | .diag n A D => ⟨n + n, diag n (pointFn g (n + n)) (diagFn g n) A D⟩
  | .int N T D => ⟨N, int N (diagFn g N) T D⟩
  | .hyper N x D => ⟨N, hyper N (intFn g N) (hyperFn g N) x D⟩
  | .set N x D => ⟨N, set N (intFn g N) (hyperFn g N) (setFn g N) x D⟩
  | .obj N X D => ⟨N, obj N (pointFn g N) (intFn g N) (setFn g N) (objFn g N) X D⟩

section Assemble

variable {point : ∀ N : ℕ, PointFn N} {diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n}
  {int : ∀ N : ℕ, DiagFn N → IntFn N} {hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N}
  {set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N}
  {obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N} {g : Req → Ans}

@[simp]
theorem pointFn_assemble (N : ℕ) :
    pointFn (assemble point diag int hyper set obj g) N = point N := by
  funext v D
  simp [pointFn, assemble]

@[simp]
theorem diagFn_assemble (n : ℕ) :
    diagFn (assemble point diag int hyper set obj g) n =
      diag n (pointFn g (n + n)) (diagFn g n) := by
  funext A D
  simp [diagFn, assemble]

@[simp]
theorem intFn_assemble (N : ℕ) :
    intFn (assemble point diag int hyper set obj g) N = int N (diagFn g N) := by
  funext T D
  simp [intFn, assemble]

@[simp]
theorem hyperFn_assemble (N : ℕ) :
    hyperFn (assemble point diag int hyper set obj g) N =
      hyper N (intFn g N) (hyperFn g N) := by
  funext x D
  simp [hyperFn, assemble]

@[simp]
theorem setFn_assemble (N : ℕ) :
    setFn (assemble point diag int hyper set obj g) N =
      set N (intFn g N) (hyperFn g N) (setFn g N) := by
  funext x D
  simp [setFn, assemble]

@[simp]
theorem objFn_assemble (N : ℕ) :
    objFn (assemble point diag int hyper set obj g) N =
      obj N (pointFn g N) (intFn g N) (setFn g N) (objFn g N) := by
  funext X D
  simp [objFn, assemble]

end Assemble

/-! ### Toolkit (stage F1) -/

/-- **[SW19, Prelim. 4]**: `merge l` is the smallest labeling coset containing the cosets of a
nonempty list `l` (`⟨Δ₁ρ₁, …, Δ_rρ_r⟩`). Its isomorphism invariance (`φ⁻¹⟨𝒮⟩ = ⟨φ⁻¹𝒮⟩`,
[GS15, Lemma 9.1]) follows from minimality. -/
def MergeSpec (merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N) : Prop :=
  ∀ (N : ℕ) (l : List (LCoset N)), l ≠ [] →
    (∀ c ∈ l, c.carrier ⊆ (merge l).carrier) ∧
      ∀ E : LCoset N, (∀ c ∈ l, c.carrier ⊆ E.carrier) → (merge l).carrier ⊆ E.carrier

/-- **The branches of the transitive cases** (Lemmas 5, 12, 15): for a set of labels `B`
(`= A₁^Can`), `branches D B` lists the classes of the labelings of `D` under
`ℓ ~ ℓ' ↔ ℓ⁻¹(B) = ℓ'⁻¹(B)`, one labeling coset per class, with its representative in the class.
These are [SW19]'s cosets `ρ δᵢ^Can Ψ^Can` for `Ψ^Can = Stab_{Δ^Can}(A₁^Can, A₂^Can)` when `Δ`
stabilizes `A` and `B ⊆ A^Can`. -/
def BranchesSpec (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)) : Prop :=
  ∀ (N : ℕ) (D : LCoset N) (B : Finset (Fin N)),
    (∀ c ∈ branches D B, c.1 ∈ D.carrier ∧ ∀ ℓ, ℓ ∈ c.carrier ↔
      ℓ ∈ D.carrier ∧ B.map ℓ⁻¹.toEmbedding = B.map c.1⁻¹.toEmbedding) ∧
    (∀ ℓ ∈ D.carrier, ∃ c ∈ branches D B, ℓ ∈ c.carrier) ∧
    (branches D B).Pairwise fun c c' => B.map c.1⁻¹.toEmbedding ≠ B.map c'.1⁻¹.toEmbedding

/-- **The canonical half** `A₁^Can` (transitive cases): a set of `⌊|A|/2⌋` labels of
`A^Can = ρ(A)` that depends only on `A^Can`, which is invariant under relabeling when `Δ`
stabilizes `A`. -/
def HalfSpec (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) : Prop :=
  ∀ (N : ℕ) (D : LCoset N) (A : Finset (Fin N)), Stabilizes D.group A →
    half D A ⊆ A.map D.1.toEmbedding ∧ (half D A).card = A.card / 2 ∧
      ∀ (φ : Perm (Fin N)) (D' : LCoset N), HFObj.IsoBy φ D.obj D'.obj →
        half D' (A.map φ.toEmbedding) = half D A

/-- **A canonical orbit** (intransitive cases): for nonempty `A` stabilized by `Δ`, an orbit of
`Δ` contained in `A`, chosen isomorphism invariantly: relabeling `(A, Δρ)` by `φ` relabels the
chosen orbit. -/
def MinOrbitSpec (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) : Prop :=
  ∀ (N : ℕ) (D : LCoset N) (A : Finset (Fin N)), A.Nonempty → Stabilizes D.group A →
    (∃ a ∈ A, ∀ v, v ∈ minOrbit D A ↔ ∃ σ ∈ D.group, σ a = v) ∧
      ∀ (φ : Perm (Fin N)) (D' : LCoset N), HFObj.IsoBy φ D.obj D'.obj →
        minOrbit D' (A.map φ.toEmbedding) = (minOrbit D A).map φ.toEmbedding

/-- **The lifted labeling coset** `Label(S)↑V = {γ ∈ Label(V) | γ|_S ∈ Label(S)}`: the labelings
mapping `S` onto the labels `0, …, |S| - 1`. Its automorphism group is `Stab(S)`. -/
def LiftLabelSpec (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N) : Prop :=
  ∀ (N : ℕ) (S : Finset (Fin N)) (γ : Perm (Fin N)),
    γ ∈ (liftLabel S).carrier ↔ ∀ v, v ∈ S ↔ (γ v : ℕ) < S.card

/-- **Lifted restrictions** (the cosets `Γᵢ` of Lemma 15): for `Θ ≤ Stab(B)`,
`{γ | γ|_B ∈ Θτ|_B}`. -/
def LiftRestrSpec (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N) : Prop :=
  ∀ (N : ℕ) (C : LCoset N) (B : Finset (Fin N)), Stabilizes C.group B →
    ∀ γ, γ ∈ (liftRestr C B).carrier ↔ ∃ ℓ ∈ C.carrier, ∀ b ∈ B, γ b = ℓ b

/-- **Equality of restrictions** `Θτ|_B = Θ'τ'|_B`, decided for groups stabilizing `B`. -/
def RestrEqTestSpec (restrEqTest : ∀ {N : ℕ}, LCoset N → LCoset N → Finset (Fin N) → Bool) :
    Prop :=
  ∀ (N : ℕ) (C C' : LCoset N) (B : Finset (Fin N)), Stabilizes C.group B →
    Stabilizes C'.group B → (restrEqTest C C' B = true ↔ RestrEq C C' B)

/-- **The doubled labeling coset of Lemma 8**: `double T D = {λ_U}` with `λ_U` acting as a labeling
`λ` of `D` on the first block `V` and as a labeling `γ` of `T` on the second block `Ṽ`
(`λ_U(ṽᵢ) = γ(vᵢ) + |V|`, `λ_U(vⱼ) = λ(vⱼ)`). -/
def DoubleSpec (double : ∀ {N : ℕ}, LCoset N → LCoset N → LCoset (N + N)) : Prop :=
  ∀ (N : ℕ) (T D : LCoset N) (u : Perm (Fin (N + N))),
    u ∈ (double T D).carrier ↔
      ∃ ℓ ∈ D.carrier, ∃ γ ∈ T.carrier, u = PermGroup.sumPerm N N (ℓ, γ)

/-! ### Canonical keys (stage F2) -/

/-- **Keys of labeling cosets**: equal exactly for equal sets of labelings. -/
def CosetKeySpec (cosetKey : ∀ {N : ℕ}, LCoset N → List ℕ) : Prop :=
  ∀ (N : ℕ) (C C' : LCoset N), cosetKey C = cosetKey C' ↔ C.carrier = C'.carrier

/-- **Canonical serialization of objects** (plan, D4): equal exactly for equal encoded objects.
With Mathlib's lexicographic order on `List ℕ` it orders the objects linearly (up to
`HFObj.IsoBy 1`), which is all [SW19]'s order `≺` is used for (plan §6, E9). -/
def SerSpec (ser : ∀ {N : ℕ}, HFObj N → List ℕ) : Prop :=
  ∀ (N : ℕ) (X Y : HFObj N), ser X = ser Y ↔ HFObj.IsoBy 1 X Y

end ShortestVectorLIP.Algorithm.SW19
