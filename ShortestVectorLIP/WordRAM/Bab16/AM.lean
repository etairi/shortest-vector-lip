import GraphIso.Cost.WellFormed

/-!
# [Bab16], route A: a first-order abstract machine for the cost language

Stage 1 of the verified compiler from graph-iso-lean's cost language (`GraphIso.Cost.Prog`,
vendored in `GraphIsoLean/`) to our word RAM (`docs/notes/Bab16-routeA-probe.md`, §6). This file
defines the target of the first stage: an abstract machine (AM) with a flat table of labelled
instructions, a persistent environment, an accumulator and an explicit call stack. The compiler
is in `ShortestVectorLIP/WordRAM/Bab16/AMCompile.lean`, the simulation of `GraphIso.Cost.eval` in
`ShortestVectorLIP/WordRAM/Bab16/AMSim.lean`. No numbered lemma of the paper corresponds to this
file; it serves the removal of the cited algorithm [Bab16] (Shell step 1 of `spherical.tex`).

* **Values** (`AMVal`) are dependent pairs `⟨t, x⟩` of a type of the cost language and a Lean
  value of that type.
* **Instructions** (`Instr`) carry their successor labels explicitly; the operands are
  environment indices (distance from the top of the environment), computed statically by the
  compiler from de Bruijn levels.
* **Configurations** (`Cfg`): the label `pc`, the environment `env` (top first), the accumulator
  `acc` and the call stack `stk` of frames `(return label, saved environment)`.
* **Steps** (`Step`) are a relation with one constructor per instruction and outcome; every
  premise is typed, so a step never consults a value at a wrong type. Each step carries a
  **weight**: the charged cost `Prim.cost` of a primitive, and `1` for every other step. `Steps`
  is the reflexive-transitive closure with weights added.

The word-RAM stage implements one `Step` per iteration of a fixed dispatch loop.
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open GraphIso.Cost

/-- Values of the abstract machine: a type of the cost language with a value of that type. -/
abbrev AMVal : Type := Σ t : Ty, t.denote

/-- Instructions of the abstract machine. Labels are natural numbers; `i`, `ixs` are
environment indices counted from the top. -/
inductive Instr where
  /-- `acc := env[i]`, then go to `next`. -/
  | mov (i next : ℕ)
  /-- Push `acc` onto the environment, then go to `next`. -/
  | push (next : ℕ)
  /-- Drop the top `n` entries of the environment, then go to `next`. -/
  | pop (n next : ℕ)
  /-- `acc := p (env[i₁], …, env[iₖ])`, then go to `next`. -/
  | prim {args : List Ty} {t : Ty} (p : Prim args t) (is : List ℕ) (next : ℕ)
  /-- Go to `lt` if `env[i]` is `true`, to `lf` if it is `false`. -/
  | ite (i lt lf : ℕ)
  /-- If `env[i]` is `none` go to `lnone`; if it is `some v`, push `v` and go to `lsome`. -/
  | caseOpt (i lnone lsome : ℕ)
  /-- If `env[i]` is `[]` go to `lnil`; if it is `x :: xs`, push `x`, then `xs`, and go to
  `lcons`. -/
  | caseList (i lnil lcons : ℕ)
  /-- One test of a fold: the top of the environment is the remaining list. If it is `[]`, drop
  it and go to `lexit`; if it is `x :: xs`, replace it by `xs`, push `acc` and `x`, and go to
  `lbody`. -/
  | foldStep (lbody lexit : ℕ)
  /-- The end of a loop body: `acc` is the body's result and the top of the environment the
  state. On `some s'`, drop the state, set `acc := s'` and go to `lback`; on `none`, drop the
  state into `acc` and go to `lexit`. -/
  | loopEnd (lback lexit : ℕ)
  /-- A recursive call on `env[i]`: push the frame `(lret, env)`, start the environment
  `[env[i]]` and go to `lbody`. -/
  | call (i lbody lret : ℕ)
  /-- Return from the procedure body: pop a frame and restore its label and environment. -/
  | ret
  /-- Stop. -/
  | halt

/-- Configurations of the abstract machine. -/
structure Cfg where
  /-- The label of the next instruction. -/
  pc : ℕ
  /-- The environment, top first. -/
  env : List AMVal
  /-- The accumulator. -/
  acc : AMVal
  /-- The call stack: return labels with the saved environments. -/
  stk : List (ℕ × List AMVal)

/-- The arguments of a primitive, read from the environment at the given indices. -/
inductive ArgsAt (env : List AMVal) : {ts : List Ty} → List ℕ → Args Ty.denote ts → Prop where
  | nil : ArgsAt env [] .nil
  | cons {t : Ty} {ts : List Ty} {i : ℕ} {is : List ℕ} {x : t.denote} {xs : Args Ty.denote ts} :
      env[i]? = some ⟨t, x⟩ → ArgsAt env is xs → ArgsAt env (i :: is) (.cons x xs)

/-- One step of the abstract machine on the table `tbl`, with its weight. -/
inductive Step (tbl : ℕ → Instr) : Cfg → Cfg → ℕ → Prop where
  | mov {pc i l : ℕ} {env : List AMVal} {acc v : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .mov i l → env[i]? = some v → Step tbl ⟨pc, env, acc, stk⟩ ⟨l, env, v, stk⟩ 1
  | push {pc l : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .push l → Step tbl ⟨pc, env, acc, stk⟩ ⟨l, acc :: env, acc, stk⟩ 1
  | pop {pc n l : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .pop n l → Step tbl ⟨pc, env, acc, stk⟩ ⟨l, env.drop n, acc, stk⟩ 1
  | prim {pc l : ℕ} {args : List Ty} {t : Ty} {p : Prim args t} {is : List ℕ}
      {xs : Args Ty.denote args} {env : List AMVal} {acc : AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .prim p is l → ArgsAt env is xs →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨l, env, ⟨t, p.eval xs⟩, stk⟩ (p.cost xs)
  | iteTrue {pc i lt lf : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .ite i lt lf → env[i]? = some ⟨.bool, true⟩ →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨lt, env, acc, stk⟩ 1
  | iteFalse {pc i lt lf : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .ite i lt lf → env[i]? = some ⟨.bool, false⟩ →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨lf, env, acc, stk⟩ 1
  | optNone {pc i ln ls : ℕ} {a : Ty} {env : List AMVal} {acc : AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .caseOpt i ln ls → env[i]? = some ⟨.option a, none⟩ →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨ln, env, acc, stk⟩ 1
  | optSome {pc i ln ls : ℕ} {a : Ty} {v : a.denote} {env : List AMVal} {acc : AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .caseOpt i ln ls → env[i]? = some ⟨.option a, some v⟩ →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨ls, ⟨a, v⟩ :: env, acc, stk⟩ 1
  | listNil {pc i ln lc : ℕ} {a : Ty} {env : List AMVal} {acc : AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .caseList i ln lc → env[i]? = some ⟨.list a, []⟩ →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨ln, env, acc, stk⟩ 1
  | listCons {pc i ln lc : ℕ} {a : Ty} {x : a.denote} {xs : List a.denote} {env : List AMVal}
      {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .caseList i ln lc → env[i]? = some ⟨.list a, x :: xs⟩ →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨lc, ⟨.list a, xs⟩ :: ⟨a, x⟩ :: env, acc, stk⟩ 1
  | foldNil {pc lb le : ℕ} {a : Ty} {rest : List AMVal} {acc : AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .foldStep lb le →
      Step tbl ⟨pc, ⟨.list a, []⟩ :: rest, acc, stk⟩ ⟨le, rest, acc, stk⟩ 1
  | foldCons {pc lb le : ℕ} {a : Ty} {x : a.denote} {xs : List a.denote} {rest : List AMVal}
      {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .foldStep lb le →
      Step tbl ⟨pc, ⟨.list a, x :: xs⟩ :: rest, acc, stk⟩
        ⟨lb, ⟨a, x⟩ :: acc :: ⟨.list a, xs⟩ :: rest, acc, stk⟩ 1
  | loopNone {pc lb le : ℕ} {s : Ty} {u : AMVal} {rest : List AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .loopEnd lb le →
      Step tbl ⟨pc, u :: rest, ⟨.option s, none⟩, stk⟩ ⟨le, rest, u, stk⟩ 1
  | loopSome {pc lb le : ℕ} {s : Ty} {v : s.denote} {u : AMVal} {rest : List AMVal}
      {stk : List (ℕ × List AMVal)} :
      tbl pc = .loopEnd lb le →
      Step tbl ⟨pc, u :: rest, ⟨.option s, some v⟩, stk⟩ ⟨lb, rest, ⟨s, v⟩, stk⟩ 1
  | call {pc i lb lr : ℕ} {env : List AMVal} {acc v : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .call i lb lr → env[i]? = some v →
      Step tbl ⟨pc, env, acc, stk⟩ ⟨lb, [v], acc, (lr, env) :: stk⟩ 1
  | ret {pc l : ℕ} {env e : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)} :
      tbl pc = .ret → Step tbl ⟨pc, env, acc, (l, e) :: stk⟩ ⟨l, e, acc, stk⟩ 1

/-- Runs of the abstract machine: finitely many steps, with their weights added. -/
inductive Steps (tbl : ℕ → Instr) : Cfg → Cfg → ℕ → Prop where
  | refl (c : Cfg) : Steps tbl c c 0
  | step {c c' c'' : Cfg} {w W : ℕ} : Step tbl c c' w → Steps tbl c' c'' W →
      Steps tbl c c'' (w + W)

namespace Steps

variable {tbl : ℕ → Instr}

/-- A single step is a run. -/
theorem single {c c' : Cfg} {w : ℕ} (h : Step tbl c c' w) : Steps tbl c c' w := by
  simpa using Steps.step h (.refl c')

/-- Runs compose, and their weights add. -/
theorem trans {c c' c'' : Cfg} {W W' : ℕ} (h : Steps tbl c c' W) (h' : Steps tbl c' c'' W') :
    Steps tbl c c'' (W + W') := by
  induction h with
  | refl => simpa using h'
  | step hs _ ih => simpa [Nat.add_assoc] using Steps.step hs (ih h')

/-- A step followed by a run. -/
theorem cons {c c' c'' : Cfg} {w W : ℕ} (h : Step tbl c c' w) (h' : Steps tbl c' c'' W) :
    Steps tbl c c'' (w + W) :=
  .step h h'

/-- A run followed by a step. -/
theorem snoc {c c' c'' : Cfg} {W w : ℕ} (h : Steps tbl c c' W) (h' : Step tbl c' c'' w) :
    Steps tbl c c'' (W + w) :=
  h.trans (single h')

end Steps

/-- No step starts at a `halt`. -/
theorem Step.not_halt {tbl : ℕ → Instr} {c c' : Cfg} {w : ℕ} (h : Step tbl c c' w) :
    tbl c.pc ≠ .halt := by
  cases h <;> simp_all

/-- Every step has weight at least `1`. -/
theorem Step.one_le_weight {tbl : ℕ → Instr} {c c' : Cfg} {w : ℕ} (h : Step tbl c c' w) :
    1 ≤ w := by
  cases h with
  | prim => exact Prim.one_le_cost _ _
  | _ => exact Nat.le_refl 1

end ShortestVectorLIP.WordRAM.Bab16
