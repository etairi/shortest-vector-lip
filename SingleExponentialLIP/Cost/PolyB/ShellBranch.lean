import SingleExponentialLIP.Cost.PolyB.ShellData
import SingleExponentialLIP.WordRAM.Shell.Branch
import SingleExponentialLIP.WordRAM.Shell.GramGraph

/-!
# Growth classes of the word-RAM cost functions: Steps 1–2 and the [Bab16] calls

Compositional growth lemmas (`Cost/PolyB.lean`, `Cost/PolyB/LogLog.lean`), tagged `@[fun_prop]`, for
the cost functions of Steps 1–2 of the shell step of Algorithm 1.1 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (`WordRAM/Shell/Branch.lean`: the
branch selection, the cut core, the gate of the window test) and of the graph-isomorphism layer of
the base cases (`WordRAM/Shell/GramGraph.lean`: the Gram graphs, the individualization search, the
transporter of [Bab16]). Continues `Cost/PolyB/ShellData.lean`.

## Main results

* `F_polyB` for each such cost function `F`, for `PolyB` arguments, except as follows.
* **The [Bab16] layer** is `PolyB` for a fixed code `C` and an `ExpLogLogB` number of points `A`:
  `GramQueryW.callBound_polyB` (`citedQuasiPolyBound C.c (2 (A + A²))`), and through it
  `GramQueryW.time`, `IndivSearchW.*`, `AutRepW.time`, `AutGensW.*`, `FindIsoW.*`,
  `GramTransporterW.time_polyB`, `GramTransporterW.alloc_polyB` (the flag `d` of
  `IndivSearchW.time` is fixed). At an arbitrary polynomial `A` the [Bab16] bound is
  quasi-polynomial; the base cases of Step 1 run it at `A < baseA n` (`Cost/PolyB/ShellStep.lean`).
* `ExpB` hypotheses (only through `Nat.log`): `ShellBranchW.GateW.time` in `A`, `D`, and
  `ShellBranchW.BranchW.time` in the block parameter `D`.

The statements are generated and proved as described in `Cost/PolyB/ShellData.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Shell/Branch.lean` -/

/-- `ShellBranchW.GateW.time` is polynomial (`PolyB`) for `ExpB` `A`, `D`. -/
@[fun_prop]
theorem ShellBranchW.GateW.time_polyB {A D : α → ℕ} (hA : ExpB sz A) (hD : ExpB sz D) :
    PolyB sz (fun x => ShellBranchW.GateW.time (A x) (D x)) := by
  unfold ShellBranchW.GateW.time; fun_prop

/-- `ShellBranchW.StarListsW.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellBranchW.StarListsW.bodyTime_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellBranchW.StarListsW.bodyTime (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellBranchW.StarListsW.bodyTime; fun_prop

/-- `ShellBranchW.StarListsW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellBranchW.StarListsW.time_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellBranchW.StarListsW.time (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellBranchW.StarListsW.time; fun_prop

/-- `ShellBranchW.CutCoreW.cutBits` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `d`, `s`, `β`. -/
@[fun_prop]
theorem ShellBranchW.CutCoreW.cutBits_polyB {c n d s β : α → ℕ} (hc : PolyB sz c) (hn : PolyB sz n)
    (hd : PolyB sz d) (hs : PolyB sz s) (hβ : PolyB sz β) :
    PolyB sz (fun x => ShellBranchW.CutCoreW.cutBits (c x) (n x) (d x) (s x) (β x)) := by
  unfold ShellBranchW.CutCoreW.cutBits; fun_prop

/-- `ShellBranchW.CutCoreW.time` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `k`, `d`, `s`, `β`,
`ℓ`, `L`. -/
@[fun_prop]
theorem ShellBranchW.CutCoreW.time_polyB {c n k d s β ℓ L : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hk : PolyB sz k) (hd : PolyB sz d) (hs : PolyB sz s) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellBranchW.CutCoreW.time (c x) (n x) (k x) (d x) (s x) (β x) (ℓ x)
      (L x)) := by
  unfold ShellBranchW.CutCoreW.time; fun_prop

/-- `ShellBranchW.BranchW.tailTime` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `n'`, `A`, `d`,
`s`, `s'`, `β`, `ℓ`. -/
@[fun_prop]
theorem ShellBranchW.BranchW.tailTime_polyB {c n n' A d s s' β ℓ : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hs : PolyB sz s)
    (hs' : PolyB sz s') (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ShellBranchW.BranchW.tailTime (c x) (n x) (n' x) (A x) (d x) (s x) (s' x)
      (β x) (ℓ x)) := by
  unfold ShellBranchW.BranchW.tailTime; fun_prop

/-- `ShellBranchW.BranchW.midTime` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `n'`, `A`, `d`,
`s`, `s'`, `β`, `ℓ`. -/
@[fun_prop]
theorem ShellBranchW.BranchW.midTime_polyB {c n n' A d s s' β ℓ : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hs : PolyB sz s)
    (hs' : PolyB sz s') (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ShellBranchW.BranchW.midTime (c x) (n x) (n' x) (A x) (d x) (s x) (s' x)
      (β x) (ℓ x)) := by
  unfold ShellBranchW.BranchW.midTime; fun_prop

/-- `ShellBranchW.BranchW.time` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `n'`, `A`, `d`, `s`,
`s'`, `β`, `ℓ` and `ExpB` `D`. -/
@[fun_prop]
theorem ShellBranchW.BranchW.time_polyB {c n n' A d s s' β ℓ D : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hs : PolyB sz s)
    (hs' : PolyB sz s') (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hD : ExpB sz D) :
    PolyB sz (fun x => ShellBranchW.BranchW.time (c x) (n x) (n' x) (A x) (d x) (s x) (s' x) (β x)
      (ℓ x) (D x)) := by
  unfold ShellBranchW.BranchW.time; fun_prop

/-- `ShellBranchW.StarListsW.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellBranchW.StarListsW.alloc_polyB {k ℓ L : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ)
    (hL : PolyB sz L) :
    PolyB sz (fun x => ShellBranchW.StarListsW.alloc (k x) (ℓ x) (L x)) := by
  unfold ShellBranchW.StarListsW.alloc; fun_prop

/-- `ShellBranchW.CutCoreW.alloc` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `k`, `d`, `s`, `β`,
`ℓ`, `L`. -/
@[fun_prop]
theorem ShellBranchW.CutCoreW.alloc_polyB {c n k d s β ℓ L : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hk : PolyB sz k) (hd : PolyB sz d) (hs : PolyB sz s) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellBranchW.CutCoreW.alloc (c x) (n x) (k x) (d x) (s x) (β x) (ℓ x)
      (L x)) := by
  unfold ShellBranchW.CutCoreW.alloc; fun_prop

/-- `ShellBranchW.BranchW.tailAlloc` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `n'`, `A`, `d`,
`s`, `s'`, `β`, `ℓ`. -/
@[fun_prop]
theorem ShellBranchW.BranchW.tailAlloc_polyB {c n n' A d s s' β ℓ : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hs : PolyB sz s)
    (hs' : PolyB sz s') (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ShellBranchW.BranchW.tailAlloc (c x) (n x) (n' x) (A x) (d x) (s x) (s' x)
      (β x) (ℓ x)) := by
  unfold ShellBranchW.BranchW.tailAlloc; fun_prop

/-- `ShellBranchW.BranchW.midAlloc` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `n'`, `A`, `d`,
`s`, `s'`, `β`, `ℓ`. -/
@[fun_prop]
theorem ShellBranchW.BranchW.midAlloc_polyB {c n n' A d s s' β ℓ : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hs : PolyB sz s)
    (hs' : PolyB sz s') (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ShellBranchW.BranchW.midAlloc (c x) (n x) (n' x) (A x) (d x) (s x) (s' x)
      (β x) (ℓ x)) := by
  unfold ShellBranchW.BranchW.midAlloc; fun_prop

/-- `ShellBranchW.BranchW.alloc` is polynomial (`PolyB`) for `PolyB` `c`, `n`, `n'`, `A`, `d`, `s`,
`s'`, `β`, `ℓ`. -/
@[fun_prop]
theorem ShellBranchW.BranchW.alloc_polyB {c n n' A d s s' β ℓ : α → ℕ} (hc : PolyB sz c)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hs : PolyB sz s)
    (hs' : PolyB sz s') (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ShellBranchW.BranchW.alloc (c x) (n x) (n' x) (A x) (d x) (s x) (s' x) (β x)
      (ℓ x)) := by
  unfold ShellBranchW.BranchW.alloc; fun_prop

/-! ### `WordRAM/Shell/GramGraph.lean` -/

/-- `RatEqW.time` is polynomial (`PolyB`) for `PolyB` `l₁`, `l₂`. -/
@[fun_prop]
theorem RatEqW.time_polyB {l₁ l₂ : α → ℕ} (hl₁ : PolyB sz l₁) (hl₂ : PolyB sz l₂) :
    PolyB sz (fun x => RatEqW.time (l₁ x) (l₂ x)) := by
  unfold RatEqW.time; fun_prop

/-- `GramColorsW.eqTime` is polynomial (`PolyB`) for `PolyB` `ℓ`. -/
@[fun_prop]
theorem GramColorsW.eqTime_polyB {ℓ : α → ℕ} (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramColorsW.eqTime (ℓ x)) := by
  unfold GramColorsW.eqTime; fun_prop

/-- `GramColorsW.time` is polynomial (`PolyB`) for `PolyB` `A`, `A'`, `ℓ`. -/
@[fun_prop]
theorem GramColorsW.time_polyB {A A' ℓ : α → ℕ} (hA : PolyB sz A) (hA' : PolyB sz A')
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramColorsW.time (A x) (A' x) (ℓ x)) := by
  unfold GramColorsW.time; fun_prop

/-- `GramGraphW.time` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem GramGraphW.time_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => GramGraphW.time (A x)) := by
  unfold GramGraphW.time; fun_prop

/-- `IndivSearchW.frontTime` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem IndivSearchW.frontTime_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => IndivSearchW.frontTime (A x)) := by
  unfold IndivSearchW.frontTime; fun_prop

/-- `GramQueryW.callBound` is polynomial (`PolyB`) for fixed `C` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem GramQueryW.callBound_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A : α → ℕ}
    (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => GramQueryW.callBound C (A x)) := by
  unfold GramQueryW.callBound; fun_prop

/-- `GramQueryW.time` is polynomial (`PolyB`) for fixed `C` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem GramQueryW.time_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A : α → ℕ}
    (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => GramQueryW.time C (A x)) := by
  unfold GramQueryW.time; fun_prop

/-- `IndivSearchW.initTime` is polynomial (`PolyB`) for fixed `C`, `d` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem IndivSearchW.initTime_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) (d : Bool)
    {A : α → ℕ} (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => IndivSearchW.initTime C (A x) d) := by
  unfold IndivSearchW.initTime; fun_prop

/-- `IndivSearchW.levelTime` is polynomial (`PolyB`) for fixed `C` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem IndivSearchW.levelTime_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A : α → ℕ}
    (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => IndivSearchW.levelTime C (A x)) := by
  unfold IndivSearchW.levelTime; fun_prop

/-- `IndivSearchW.time` is polynomial (`PolyB`) for fixed `C`, `d` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem IndivSearchW.time_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) (d : Bool)
    {A : α → ℕ} (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => IndivSearchW.time C (A x) d) := by
  unfold IndivSearchW.time; fun_prop

/-- `FindIsoW.time` is polynomial (`PolyB`) for fixed `C`, `ExpLogLogB` `A` and `PolyB` `ℓ`. -/
@[fun_prop]
theorem FindIsoW.time_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A ℓ : α → ℕ}
    (hA : ExpLogLogB sz A) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => FindIsoW.time C (A x) (ℓ x)) := by
  unfold FindIsoW.time; fun_prop

/-- `AutRepW.time` is polynomial (`PolyB`) for fixed `C` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem AutRepW.time_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A : α → ℕ}
    (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => AutRepW.time C (A x)) := by
  unfold AutRepW.time; fun_prop

/-- `AutGensW.time` is polynomial (`PolyB`) for fixed `C`, `ExpLogLogB` `A` and `PolyB` `ℓ`. -/
@[fun_prop]
theorem AutGensW.time_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A ℓ : α → ℕ}
    (hA : ExpLogLogB sz A) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => AutGensW.time C (A x) (ℓ x)) := by
  unfold AutGensW.time; fun_prop

/-- `GramTransporterW.time` is polynomial (`PolyB`) for fixed `C`, `ExpLogLogB` `A` and `PolyB` `ℓ`.
-/
@[fun_prop]
theorem GramTransporterW.time_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O)
    {A ℓ : α → ℕ} (hA : ExpLogLogB sz A) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramTransporterW.time C (A x) (ℓ x)) := by
  unfold GramTransporterW.time; fun_prop

/-- `GramColorsW.alloc` is polynomial (`PolyB`) for `PolyB` `A`, `A'`. -/
@[fun_prop]
theorem GramColorsW.alloc_polyB {A A' : α → ℕ} (hA : PolyB sz A) (hA' : PolyB sz A') :
    PolyB sz (fun x => GramColorsW.alloc (A x) (A' x)) := by
  unfold GramColorsW.alloc; fun_prop

/-- `GramGraphW.gsize` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem GramGraphW.gsize_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => GramGraphW.gsize (A x)) := by
  unfold GramGraphW.gsize; fun_prop

/-- `IndivSearchW.area` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem IndivSearchW.area_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => IndivSearchW.area (A x)) := by
  unfold IndivSearchW.area; fun_prop

/-- `IndivSearchW.alloc` is polynomial (`PolyB`) for fixed `C` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem IndivSearchW.alloc_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A : α → ℕ}
    (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => IndivSearchW.alloc C (A x)) := by
  unfold IndivSearchW.alloc; fun_prop

/-- `FindIsoW.alloc` is polynomial (`PolyB`) for fixed `C`, `ExpLogLogB` `A` and `PolyB` `A'`. -/
@[fun_prop]
theorem FindIsoW.alloc_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A A' : α → ℕ}
    (hA : ExpLogLogB sz A) (hA' : PolyB sz A') :
    PolyB sz (fun x => FindIsoW.alloc C (A x) (A' x)) := by
  unfold FindIsoW.alloc; fun_prop

/-- `AutGensW.alloc` is polynomial (`PolyB`) for fixed `C` and `ExpLogLogB` `A`. -/
@[fun_prop]
theorem AutGensW.alloc_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {A : α → ℕ}
    (hA : ExpLogLogB sz A) :
    PolyB sz (fun x => AutGensW.alloc C (A x)) := by
  unfold AutGensW.alloc; fun_prop

/-- `GramTransporterW.alloc` is polynomial (`PolyB`) for fixed `C`, `ExpLogLogB` `A` and `PolyB`
`A'`. -/
@[fun_prop]
theorem GramTransporterW.alloc_polyB {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O)
    {A A' : α → ℕ} (hA : ExpLogLogB sz A) (hA' : PolyB sz A') :
    PolyB sz (fun x => GramTransporterW.alloc C (A x) (A' x)) := by
  unfold GramTransporterW.alloc; fun_prop

end SingleExponentialLIP.WordRAM
