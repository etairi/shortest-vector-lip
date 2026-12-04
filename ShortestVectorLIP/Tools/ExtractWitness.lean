import Lean

/-!
# Witnesses of existential proofs as computable definitions

The time constants of several word-RAM codes (the `c` fields of the cited codes of [SW19],
[KL90] and [LST26], see `WordRAM/KL90/RepW10.lean` and `WordRAM/SW19/CoCostAll.lean`) come
from existence proofs `∃ c, P c` built from the growth classes of `Cost/PolyB.lean`, whose
witnesses `fun_prop` assembles inside proofs. Choosing the constant with `Classical.choose` makes
the code, and every definition that carries it, noncomputable. This file provides a command that
instead reads the witness off the existing proof:

```
/-- doc -/
extract_witness X (b₁ : β₁) … (bₖ : βₖ) := proof
```

where `proof : ∃ x : α, P x` (after unfolding reducible definitions and, if needed, other
definitions such as `PolyB`), may mention the binders and the section variables. It reduces
`proof` to `Exists.intro w p` and adds two ordinary declarations:

* `def X (vars) (b₁ : β₁) … (bₖ : βₖ) : α := w`, compiled by the code generator (an error if it
  cannot be) and then made `@[irreducible]`, so that elaboration never unfolds the (typically
  huge) term; universe metavariables of the binders become universe parameters, as in `def`;
* `theorem X_spec (vars) (b₁ : β₁) … (bₖ : βₖ) : P (X vars b₁ … bₖ) := p`,

where `vars` are the section variables that `proof` or the binder types mention, with their
dependencies, in the order of the section. Both are checked by the kernel like any declaration
(the type of `p` is `P w`, definitionally `P (X …)`), so the tool is not trusted: it introduces no
axiom, no `implemented_by`, no `native_decide` and no `unsafe` code, and the emitted definition is
computable in Lean's sense (it may still be far too large to evaluate). The metaprogram itself is
ordinary code: the reducer recurses on a fuel argument (no `partial`).

A nested existence statement `∃ x y, P x y` is extracted in two steps: `extract_witness X := proof`
gives `X_spec : ∃ y, P X y`, and `extract_witness Y := X_spec` gives `Y_spec : P X Y`
(`FinalCost.rebaseConst`, `FinalCost.rebaseExp` in `Cost/FinalCost.lean`).

## The reduction

`Meta.whnf` never unfolds theorems. The reducer brings the proof to weak head normal form at
transparency `all`, and then

* unfolds a theorem in head position (its value, instantiated and applied to the arguments), and
  likewise a definition that `whnf` leaves in head position (a matcher or a structurally recursive
  definition whose discriminant is a proof that `whnf` cannot reduce, private ones included);
* reduces the major premise of a stuck recursor (`Exists.rec`, `And.rec`, the `casesOn` behind
  `obtain` and `match`, `Quot.lift`, …) to a constructor, then retries;
* reduces the structure of a stuck projection to a constructor, then retries;

until the head is a constructor. It never unfolds the choice functions (`Classical.choose`,
`Exists.choose`, their specifications, `Classical.indefiniteDescription`). Only the head is
reduced: the witness `w` and the proof `p` are subterms of the reduced proof as they stand.

## Failure modes

The command fails, naming the last theorems it unfolded, when the reduction gets stuck:

* **at an axiom**, typically `Quot.sound` behind `funext` or `propext`: a proof on the way rewrote
  an `∃` goal under its binder (`simp only [eq]; fun_prop` or `simpa only [eq] using h` on a
  `PolyB` goal), which casts along an equation of functions whose sides are not definitionally
  equal. Repair it by rewriting pointwise inside `PolyB.mono` instead, e.g.
  `(by fun_prop : PolyB sz rhs).mono fun a => (eq a).le`; the statement does not change;
* **at a choice function**: the proof uses `.choose_spec` of an existence statement. Extract that
  constant first (bottom-up) and use its specification;
* **at a free variable or a case split on one**: the witness depends on a hypothesis, or on a
  case distinction over the parameters that does not reduce.

It also fails when the witness mentions a noncomputable constant (extract it first) and when the
code generator rejects the definition.
-/

namespace ShortestVectorLIP.Tools.ExtractWitness

open Lean Meta Elab Command Term

/-- The choice functions and their specifications: the reducer never unfolds them. -/
def choiceConsts : List Name :=
  [``Classical.choose, ``Exists.choose, ``Classical.choose_spec, ``Exists.choose_spec,
    ``Classical.indefiniteDescription, ``Classical.choice]

/-- The default bound on the nesting depth of the reduction. -/
def defaultFuel : Nat := 100000

/-- Weak head normal form at transparency `all`, never unfolding the choice functions. -/
def whnfAll (e : Expr) : MetaM Expr :=
  withTransparency .all <|
    withCanUnfoldPred (fun _ ci => pure !(choiceConsts.contains ci.name)) <| whnf e

/-- A pretty-printed term, truncated to `n` characters. -/
def ppTrunc (e : Expr) (n : Nat := 1500) : MetaM String := do
  let s := toString (← ppExpr e)
  return if s.length ≤ n then s else String.ofList (s.toList.take n) ++ " …"

/-- The error raised when the reduction is stuck: what it is stuck at, the term, and the last
theorems unfolded on the way (outermost first). -/
def stuck {α : Type} (what : String) (e : Expr) (trail : List Name) : MetaM α := do
  throwError "extract_witness: the reduction is stuck at {what}:\n  {← ppTrunc e}\n\
    theorems unfolded on the way (outermost first, at most 15): {(trail.take 15).reverse}"

/-- Rebuild `f args` with the major premise at index `i` reduced by `red`, and reduce the result
again; fails if the result is still stuck. -/
def retryMajor (red : Expr → List Name → MetaM Expr) (e f : Expr) (args : Array Expr) (i : Nat)
    (trail : List Name) (what : String) : MetaM Expr := do
  if h : i < args.size then
    let major ← red args[i] trail
    let e' := mkAppN f (args.set i major)
    let e'' ← whnfAll e'
    if e'' == e' then
      stuck s!"{what} whose major premise reduced to a constructor but which still does not \
        reduce (a cast along an equation whose sides are not definitionally equal?)" e' trail
    return e''
  else stuck s!"a partially applied {what}" e trail

/-- **The reducer**: reduce `e` to an application of a constructor (see the module docstring).
`fuel` bounds the nesting depth; `trail` lists the theorems unfolded so far, innermost first. -/
def reduceToCtor : Nat → Expr → List Name → MetaM Expr
  | 0, e, trail => stuck "the depth bound" e trail
  | fuel + 1, e, trail => do
    let e ← whnfAll e
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n us =>
      match (← getEnv).find? n with
      | some (.ctorInfo _) => return e
      | some (.thmInfo t) =>
        if choiceConsts.contains n then
          stuck s!"the choice function `{n}` (extract that constant first)" e trail
        let v := t.value.instantiateLevelParams t.levelParams us
        reduceToCtor fuel (v.betaRev args.reverse) (n :: trail)
      | some (.recInfo r) =>
        let e' ← retryMajor (reduceToCtor fuel) e f args r.getMajorIdx trail
          s!"the recursor `{n}`"
        reduceToCtor fuel e' trail
      | some (.quotInfo q) =>
        match q.kind with
        | .ctor => return e
        | .lift =>
          let e' ← retryMajor (reduceToCtor fuel) e f args 5 trail "`Quot.lift`"
          reduceToCtor fuel e' trail
        | .ind =>
          let e' ← retryMajor (reduceToCtor fuel) e f args 4 trail "`Quot.ind`"
          reduceToCtor fuel e' trail
        | .type => stuck "a quotient type" e trail
      | some (.axiomInfo _) => stuck s!"the axiom `{n}`" e trail
      | some (.defnInfo d) =>
        -- `whnf` leaves a matcher (or a smart-unfolding definition) applied to a discriminant it
        -- cannot reduce, such as a theorem: unfold it, and the recursor case reduces the major
        if choiceConsts.contains n then
          stuck s!"the choice function `{n}` (extract that constant first)" e trail
        let v := d.value.instantiateLevelParams d.levelParams us
        reduceToCtor fuel (v.betaRev args.reverse) trail
      | _ => stuck s!"the constant `{n}`, which does not unfold" e trail
    | .proj S i s =>
      let s' ← reduceToCtor fuel s trail
      let e' := mkAppN (.proj S i s') args
      let e'' ← whnfAll e'
      if e'' == e' then stuck "a projection of a constructor that does not reduce" e' trail
      reduceToCtor fuel e'' trail
    | .fvar _ => stuck "a free variable (a hypothesis of the proof)" e trail
    | _ => stuck "a term that is not an application of a constant" e trail

/-- Reduce a proof of `∃ x, P x` to `Exists.intro w p` and return `(w, p)`. -/
def introOf (pf : Expr) (fuel : Nat := defaultFuel) : MetaM (Expr × Expr) := do
  let r ← reduceToCtor fuel pf []
  unless r.isAppOfArity ``Exists.intro 4 do
    throwError "extract_witness: the proof reduced to {← ppTrunc r}, not to `Exists.intro`"
  return (← instantiateMVars (r.getArg! 2), ← instantiateMVars (r.getArg! 3))

/-- The section variables among `secVars` that occur in `es`, closed under the variables their
types mention, in the order of the section. -/
def usedSectionVars (secVars : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut used : FVarIdSet := {}
  for e in es do
    used := (collectFVars {} (← instantiateMVars e)).fvarIds.foldl (·.insert ·) used
  for x in secVars.reverse do
    if used.contains x.fvarId! then
      let t ← instantiateMVars (← inferType x)
      used := (collectFVars {} t).fvarIds.foldl (·.insert ·) used
  return secVars.filter fun x => used.contains x.fvarId!

/-- The type of a proof of an existence statement, as `(α, P)` with the statement `@Exists α P`,
unfolding definitions (such as `PolyB`) only as far as needed. -/
def existsParts (ty : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR ty
  let ty ← if ty.isAppOfArity ``Exists 2 then pure ty else whnf ty
  unless ty.isAppOfArity ``Exists 2 do
    throwError "extract_witness: expected a proof of an existence statement `∃ x, P x`, \
      got a proof of{indentExpr ty}"
  return (ty.getArg! 0, ty.getArg! 1)

/-- The universe parameters of the given terms, in order of occurrence. -/
def levelParamsOf (es : Array Expr) : List Name :=
  (es.foldl (fun s e => collectLevelParams s e) {}).params.toList

/-- Instantiate the assigned metavariables of `e` and turn its universe metavariables into
universe parameters; fail if a term metavariable remains. -/
def closeTerm (e : Expr) : TermElabM Expr := do
  let e ← instantiateMVars (← Term.levelMVarToParam (← instantiateMVars e))
  if e.hasMVar then
    throwError "extract_witness: unassigned metavariables in{indentExpr e}"
  return e

/-- `extract_witness X binders := proof`: see the module docstring. -/
syntax (name := extractWitnessCmd) (docComment)? "extract_witness " ident
  (ppSpace bracketedBinder)* " := " term : command

/-- The elaborator of `extract_witness`. -/
@[command_elab extractWitnessCmd]
def elabExtractWitness : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let id : TSyntax `ident := ⟨stx[2]⟩
  let bs := stx[3].getArgs
  let pfStx := stx[5]
  let declName := (← getCurrNamespace) ++ id.getId
  let specName := declName.appendAfter "_spec"
  for n in [declName, specName] do
    if (← getEnv).contains n then throwError "extract_witness: `{n}` is already declared"
  runTermElabM fun secVars => Term.elabBinders bs fun xs => do
    let pf ← instantiateMVars (← Term.elabTermAndSynthesize pfStx none)
    if pf.hasMVar then
      throwError "extract_witness: the proof has unassigned metavariables{indentExpr pf}"
    let (α, P) ← existsParts (← inferType pf)
    let (w, p) ← withTheReader Core.Context
      (fun c => { c with maxRecDepth := max c.maxRecDepth 100000 }) (introOf pf)
    let env ← getEnv
    let bad := w.getUsedConstants.filter fun c =>
      choiceConsts.contains c || isNoncomputable env c
    unless bad.isEmpty do
      throwError "extract_witness: the witness mentions {bad.toList}; extract these constants \
        first (bottom-up). The witness:\n  {← ppTrunc w}"
    let binderTypes ← xs.mapM fun x => inferType x
    let vars := (← usedSectionVars secVars (#[pf] ++ binderTypes)) ++ xs
    -- the definition (the types of the section variables may still mention assigned
    -- metavariables, and universe metavariables become parameters as in `def`)
    let defType ← closeTerm (← mkForallFVars vars α)
    let defVal ← closeTerm (← mkLambdaFVars vars w)
    let lps := levelParamsOf #[defType, defVal]
    let decl := Declaration.defnDecl <| mkDefinitionValEx declName lps defType defVal
      (.regular (getMaxHeight env defVal + 1)) .safe [declName]
    addDecl decl
    compileDecl decl
    setReducibilityStatus declName .irreducible
    -- its specification
    let xApp := mkAppN (mkConst declName (lps.map mkLevelParam)) vars
    let specType ← closeTerm (← mkForallFVars vars (P.beta #[xApp]))
    let specVal ← closeTerm (← mkLambdaFVars vars p)
    let specLps := levelParamsOf #[specType, specVal]
    addDecl <| .thmDecl
      { name := specName, levelParams := specLps, type := specType, value := specVal }
    -- documentation and source ranges
    if let some doc := doc? then addDocString declName (mkNullNode bs) doc
    addDocStringCore specName s!"The specification of `{id.getId}`: the statement proved by \
      `{pfStx.prettyPrint}`, at the witness `{id.getId}` read off that proof \
      (`extract_witness`)."
    addDeclarationRangesFromSyntax declName stx id
    addDeclarationRangesFromSyntax specName stx id

end ShortestVectorLIP.Tools.ExtractWitness
