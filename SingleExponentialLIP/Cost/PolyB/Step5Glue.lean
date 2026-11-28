import SingleExponentialLIP.Cost.PolyB.Step5Frame
import SingleExponentialLIP.WordRAM.Shell.Glue

/-!
# Growth classes of the word-RAM cost functions: the gluing of Lemma 5

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the cost functions of the
gluing of Lemma 5 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* on the word RAM (`WordRAM/Shell/Glue.lean`: the extended Gram matrices, vectors and lists,
the cross records, the front of a gluing step `GlueW.FrontW`, the coordinates and halves, and the
descent of the generators `GlueW.DescW` with its bit bounds), which Step 5 runs (§3.3, "Spanning
stars": the named gluings `G_w` and the cosets `M_{z,z'}` of Eq. (16)). Continues
`Cost/PolyB/Step5Frame.lean`.

## Main results

* `F_polyB` for each such cost function `F`, for `PolyB` arguments.

The statements are generated and proved as described in `Cost/PolyB/Step5Groups.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Shell/Glue.lean` -/

/-- `GlueW.ExtGramW.time` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem GlueW.ExtGramW.time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => GlueW.ExtGramW.time (n x)) := by
  unfold GlueW.ExtGramW.time; fun_prop

/-- `GlueW.ExtVecW.time` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem GlueW.ExtVecW.time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => GlueW.ExtVecW.time (n x)) := by
  unfold GlueW.ExtVecW.time; fun_prop

/-- `GlueW.ExtListW.time` is polynomial (`PolyB`) for `PolyB` `d`, `n`. -/
@[fun_prop]
theorem GlueW.ExtListW.time_polyB {d n : α → ℕ} (hd : PolyB sz d) (hn : PolyB sz n) :
    PolyB sz (fun x => GlueW.ExtListW.time (d x) (n x)) := by
  unfold GlueW.ExtListW.time; fun_prop

/-- `GlueW.CrossW.time` is polynomial (`PolyB`) for `PolyB` `n`, `N`, `β`. -/
@[fun_prop]
theorem GlueW.CrossW.time_polyB {n N β : α → ℕ} (hn : PolyB sz n) (hN : PolyB sz N)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => GlueW.CrossW.time (n x) (N x) (β x)) := by
  unfold GlueW.CrossW.time; fun_prop

/-- `GlueW.IdxOfW.time` is polynomial (`PolyB`) for `PolyB` `L`, `β`. -/
@[fun_prop]
theorem GlueW.IdxOfW.time_polyB {L β : α → ℕ} (hL : PolyB sz L) (hβ : PolyB sz β) :
    PolyB sz (fun x => GlueW.IdxOfW.time (L x) (β x)) := by
  unfold GlueW.IdxOfW.time; fun_prop

/-- `GlueW.RecordsW.time` is polynomial (`PolyB`) for `PolyB` `N`, `L`, `β`. -/
@[fun_prop]
theorem GlueW.RecordsW.time_polyB {N L β : α → ℕ} (hN : PolyB sz N) (hL : PolyB sz L)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => GlueW.RecordsW.time (N x) (L x) (β x)) := by
  unfold GlueW.RecordsW.time; fun_prop

/-- `GlueW.FrontW.timeB` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `N₁`, `N₂`, `β`, `βv`. -/
@[fun_prop]
theorem GlueW.FrontW.timeB_polyB {n n' N₁ N₂ β βv : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hN₁ : PolyB sz N₁) (hN₂ : PolyB sz N₂) (hβ : PolyB sz β) (hβv : PolyB sz βv) :
    PolyB sz (fun x => GlueW.FrontW.timeB (n x) (n' x) (N₁ x) (N₂ x) (β x) (βv x)) := by
  unfold GlueW.FrontW.timeB; fun_prop

/-- `GlueW.FrontW.time` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `a₁`, `a₂`, `a₁'`, `a₂'`,
`d₁`, `d₂`, `m₁`, `m₂`, `β`, `βv`. -/
@[fun_prop]
theorem GlueW.FrontW.time_polyB {n n' a₁ a₂ a₁' a₂' d₁ d₂ m₁ m₂ β βv : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (ha₁ : PolyB sz a₁) (ha₂ : PolyB sz a₂) (ha₁' : PolyB sz a₁')
    (ha₂' : PolyB sz a₂') (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) (hm₁ : PolyB sz m₁)
    (hm₂ : PolyB sz m₂) (hβ : PolyB sz β) (hβv : PolyB sz βv) :
    PolyB sz (fun x => GlueW.FrontW.time (n x) (n' x) (a₁ x) (a₂ x) (a₁' x) (a₂' x) (d₁ x) (d₂ x)
      (m₁ x) (m₂ x) (β x) (βv x)) := by
  unfold GlueW.FrontW.time; fun_prop

/-- `GlueW.CoordsDW.bodyTime` is polynomial (`PolyB`) for `PolyB` `m`, `D`, `e`, `b`. -/
@[fun_prop]
theorem GlueW.CoordsDW.bodyTime_polyB {m D e b : α → ℕ} (hm : PolyB sz m) (hD : PolyB sz D)
    (he : PolyB sz e) (hb : PolyB sz b) :
    PolyB sz (fun x => GlueW.CoordsDW.bodyTime (m x) (D x) (e x) (b x)) := by
  unfold GlueW.CoordsDW.bodyTime; fun_prop

/-- `GlueW.CoordsDW.time` is polynomial (`PolyB`) for `PolyB` `m`, `D`, `e`, `b`. -/
@[fun_prop]
theorem GlueW.CoordsDW.time_polyB {m D e b : α → ℕ} (hm : PolyB sz m) (hD : PolyB sz D)
    (he : PolyB sz e) (hb : PolyB sz b) :
    PolyB sz (fun x => GlueW.CoordsDW.time (m x) (D x) (e x) (b x)) := by
  unfold GlueW.CoordsDW.time; fun_prop

/-- `GlueW.HalvesW.time` is polynomial (`PolyB`) for `PolyB` `D`, `m`. -/
@[fun_prop]
theorem GlueW.HalvesW.time_polyB {D m : α → ℕ} (hD : PolyB sz D) (hm : PolyB sz m) :
    PolyB sz (fun x => GlueW.HalvesW.time (D x) (m x)) := by
  unfold GlueW.HalvesW.time; fun_prop

/-- `GlueW.bitsC` is polynomial (`PolyB`) for `PolyB` `m`, `D`, `b`. -/
@[fun_prop]
theorem GlueW.bitsC_polyB {m D b : α → ℕ} (hm : PolyB sz m) (hD : PolyB sz D) (hb : PolyB sz b) :
    PolyB sz (fun x => GlueW.bitsC (m x) (D x) (b x)) := by
  unfold GlueW.bitsC; fun_prop

/-- `GlueW.DescW.prepTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d₁`, `d₂`, `e`, `bS`,
`βr`. -/
@[fun_prop]
theorem GlueW.DescW.prepTime_polyB {n n' d₁ d₂ e bS βr : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) (he : PolyB sz e)
    (hbS : PolyB sz bS) (hβr : PolyB sz βr) :
    PolyB sz (fun x => GlueW.DescW.prepTime (n x) (n' x) (d₁ x) (d₂ x) (e x) (bS x) (βr x)) := by
  unfold GlueW.DescW.prepTime; fun_prop

/-- `GlueW.DescW.bitsT` is polynomial (`PolyB`) for `PolyB` `D`, `βs`, `βh`. -/
@[fun_prop]
theorem GlueW.DescW.bitsT_polyB {D βs βh : α → ℕ} (hD : PolyB sz D) (hβs : PolyB sz βs)
    (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.bitsT (D x) (βs x) (βh x)) := by
  unfold GlueW.DescW.bitsT; fun_prop

/-- `GlueW.DescW.bitsD` is polynomial (`PolyB`) for `PolyB` `n`, `D`, `bS`, `βs`, `βh`. -/
@[fun_prop]
theorem GlueW.DescW.bitsD_polyB {n D bS βs βh : α → ℕ} (hn : PolyB sz n) (hD : PolyB sz D)
    (hbS : PolyB sz bS) (hβs : PolyB sz βs) (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.bitsD (n x) (D x) (bS x) (βs x) (βh x)) := by
  unfold GlueW.DescW.bitsD; fun_prop

/-- `GlueW.DescW.bitsR` is polynomial (`PolyB`) for `PolyB` `n`, `D`, `bS`, `βs`, `βh`. -/
@[fun_prop]
theorem GlueW.DescW.bitsR_polyB {n D bS βs βh : α → ℕ} (hn : PolyB sz n) (hD : PolyB sz D)
    (hbS : PolyB sz bS) (hβs : PolyB sz βs) (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.bitsR (n x) (D x) (bS x) (βs x) (βh x)) := by
  unfold GlueW.DescW.bitsR; fun_prop

/-- `GlueW.DescW.genTime` is polynomial (`PolyB`) for `PolyB` `n`, `D`, `e`, `m`, `bS`, `βs`, `βh`.
-/
@[fun_prop]
theorem GlueW.DescW.genTime_polyB {n D e m bS βs βh : α → ℕ} (hn : PolyB sz n) (hD : PolyB sz D)
    (he : PolyB sz e) (hm : PolyB sz m) (hbS : PolyB sz bS) (hβs : PolyB sz βs)
    (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.genTime (n x) (D x) (e x) (m x) (bS x) (βs x) (βh x)) := by
  unfold GlueW.DescW.genTime; fun_prop

/-- `GlueW.DescW.time` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d₁`, `d₂`, `e`, `m`, `bS`,
`βr`, `βs`, `βh`. -/
@[fun_prop]
theorem GlueW.DescW.time_polyB {n n' d₁ d₂ e m bS βr βs βh : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) (he : PolyB sz e) (hm : PolyB sz m)
    (hbS : PolyB sz bS) (hβr : PolyB sz βr) (hβs : PolyB sz βs) (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.time (n x) (n' x) (d₁ x) (d₂ x) (e x) (m x) (bS x) (βr x) (βs x)
      (βh x)) := by
  unfold GlueW.DescW.time; fun_prop

/-- `GlueW.ExtGramW.alloc` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem GlueW.ExtGramW.alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => GlueW.ExtGramW.alloc (n x)) := by
  unfold GlueW.ExtGramW.alloc; fun_prop

/-- `GlueW.ExtVecW.alloc` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem GlueW.ExtVecW.alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => GlueW.ExtVecW.alloc (n x)) := by
  unfold GlueW.ExtVecW.alloc; fun_prop

/-- `GlueW.ExtListW.alloc` is polynomial (`PolyB`) for `PolyB` `d`, `n`. -/
@[fun_prop]
theorem GlueW.ExtListW.alloc_polyB {d n : α → ℕ} (hd : PolyB sz d) (hn : PolyB sz n) :
    PolyB sz (fun x => GlueW.ExtListW.alloc (d x) (n x)) := by
  unfold GlueW.ExtListW.alloc; fun_prop

/-- `GlueW.CrossW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `N`, `β`. -/
@[fun_prop]
theorem GlueW.CrossW.alloc_polyB {n N β : α → ℕ} (hn : PolyB sz n) (hN : PolyB sz N)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => GlueW.CrossW.alloc (n x) (N x) (β x)) := by
  unfold GlueW.CrossW.alloc; fun_prop

/-- `GlueW.RecordsW.alloc` is polynomial (`PolyB`) for `PolyB` `N`. -/
@[fun_prop]
theorem GlueW.RecordsW.alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun x => GlueW.RecordsW.alloc (N x)) := by
  unfold GlueW.RecordsW.alloc; fun_prop

/-- `GlueW.FrontW.allocB` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `N₁`, `N₂`, `β`. -/
@[fun_prop]
theorem GlueW.FrontW.allocB_polyB {n n' N₁ N₂ β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hN₁ : PolyB sz N₁) (hN₂ : PolyB sz N₂) (hβ : PolyB sz β) :
    PolyB sz (fun x => GlueW.FrontW.allocB (n x) (n' x) (N₁ x) (N₂ x) (β x)) := by
  unfold GlueW.FrontW.allocB; fun_prop

/-- `GlueW.FrontW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `a₁`, `a₂`, `a₁'`, `a₂'`,
`d₁`, `d₂`, `m₁`, `m₂`, `β`. -/
@[fun_prop]
theorem GlueW.FrontW.alloc_polyB {n n' a₁ a₂ a₁' a₂' d₁ d₂ m₁ m₂ β : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (ha₁ : PolyB sz a₁) (ha₂ : PolyB sz a₂) (ha₁' : PolyB sz a₁')
    (ha₂' : PolyB sz a₂') (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) (hm₁ : PolyB sz m₁)
    (hm₂ : PolyB sz m₂) (hβ : PolyB sz β) :
    PolyB sz (fun x => GlueW.FrontW.alloc (n x) (n' x) (a₁ x) (a₂ x) (a₁' x) (a₂' x) (d₁ x) (d₂ x)
      (m₁ x) (m₂ x) (β x)) := by
  unfold GlueW.FrontW.alloc; fun_prop

/-- `GlueW.CoordsDW.stepAlloc` is polynomial (`PolyB`) for `PolyB` `m`, `D`, `e`, `b`. -/
@[fun_prop]
theorem GlueW.CoordsDW.stepAlloc_polyB {m D e b : α → ℕ} (hm : PolyB sz m) (hD : PolyB sz D)
    (he : PolyB sz e) (hb : PolyB sz b) :
    PolyB sz (fun x => GlueW.CoordsDW.stepAlloc (m x) (D x) (e x) (b x)) := by
  unfold GlueW.CoordsDW.stepAlloc; fun_prop

/-- `GlueW.CoordsDW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `D`, `e`, `b`. -/
@[fun_prop]
theorem GlueW.CoordsDW.alloc_polyB {m D e b : α → ℕ} (hm : PolyB sz m) (hD : PolyB sz D)
    (he : PolyB sz e) (hb : PolyB sz b) :
    PolyB sz (fun x => GlueW.CoordsDW.alloc (m x) (D x) (e x) (b x)) := by
  unfold GlueW.CoordsDW.alloc; fun_prop

/-- `GlueW.HalvesW.alloc` is polynomial (`PolyB`) for `PolyB` `D`, `m`. -/
@[fun_prop]
theorem GlueW.HalvesW.alloc_polyB {D m : α → ℕ} (hD : PolyB sz D) (hm : PolyB sz m) :
    PolyB sz (fun x => GlueW.HalvesW.alloc (D x) (m x)) := by
  unfold GlueW.HalvesW.alloc; fun_prop

/-- `GlueW.DescW.prepAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d₁`, `d₂`, `e`, `bS`,
`βr`. -/
@[fun_prop]
theorem GlueW.DescW.prepAlloc_polyB {n n' d₁ d₂ e bS βr : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) (he : PolyB sz e)
    (hbS : PolyB sz bS) (hβr : PolyB sz βr) :
    PolyB sz (fun x => GlueW.DescW.prepAlloc (n x) (n' x) (d₁ x) (d₂ x) (e x) (bS x) (βr x)) := by
  unfold GlueW.DescW.prepAlloc; fun_prop

/-- `GlueW.DescW.genAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `D`, `e`, `m`, `bS`, `βs`, `βh`.
-/
@[fun_prop]
theorem GlueW.DescW.genAlloc_polyB {n D e m bS βs βh : α → ℕ} (hn : PolyB sz n) (hD : PolyB sz D)
    (he : PolyB sz e) (hm : PolyB sz m) (hbS : PolyB sz bS) (hβs : PolyB sz βs)
    (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.genAlloc (n x) (D x) (e x) (m x) (bS x) (βs x) (βh x)) := by
  unfold GlueW.DescW.genAlloc; fun_prop

/-- `GlueW.DescW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d₁`, `d₂`, `e`, `m`, `bS`,
`βr`, `βs`, `βh`. -/
@[fun_prop]
theorem GlueW.DescW.alloc_polyB {n n' d₁ d₂ e m bS βr βs βh : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) (he : PolyB sz e) (hm : PolyB sz m)
    (hbS : PolyB sz bS) (hβr : PolyB sz βr) (hβs : PolyB sz βs) (hβh : PolyB sz βh) :
    PolyB sz (fun x => GlueW.DescW.alloc (n x) (n' x) (d₁ x) (d₂ x) (e x) (m x) (bS x) (βr x) (βs x)
      (βh x)) := by
  unfold GlueW.DescW.alloc; fun_prop

end SingleExponentialLIP.WordRAM
