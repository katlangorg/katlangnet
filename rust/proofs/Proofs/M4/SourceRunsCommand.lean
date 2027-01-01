import Proofs.M4.SourceRunsNumbers

/-! A command that writes the runnable copy of extracted functions.

For a function `f` of `katlang_kernel` it adds `KernelRuns.f` and the theorem
`KernelRuns.f.same`, which relates both on related arguments. A structure or
enumeration with data gets a copy and a relation in the same way. The proof
follows the term: every step has one lemma. The kernel checks each part. -/

open Lean Elab Command Meta

namespace RustM4.SourceRuns

/-- A constant between two rounds of a loop, so that the kernel returns to its outer loop. -/
def tail {α : Type} (x : α) : α := x

theorem bools_bne (a' a : Bool) (h : a' = a) (b' b : Bool) (k : b' = b) :
    @Bool.rec (fun _ => Bool) b' (Bool.not b') a' = (a != b) := by
  subst h; subst k; cases a' <;> cases b' <;> rfl

theorem step_same {γ' γ : Type} (T : γ' → γ → Prop) {δ : Type} (x' x : δ) (h : x' = x) (f' : δ → γ')
    (f : δ → γ) (t : ∀ y, T (f' y) (f y)) : T (f' x') (f x) := by subst h; exact t x'

/-- The smaller number. A run with an unknown number carries it along without unfolding it. -/
noncomputable def least (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)

theorem least_eq (a b : Nat) : least a b = min a b := by
  unfold least
  cases h : Nat.ble a b with
  | true => exact (Nat.min_eq_left (Nat.le_of_ble_eq_true h)).symm
  | false =>
    have : ¬ a ≤ b := fun k => by rw [Nat.ble_eq_true_of_le k] at h; cases h
    change b = min a b
    omega

theorem step_least (c' : Nat) (c : Aeneas.Std.Usize) (h : Num c' c)
    (i : Decidable (c > katlang_kernel.lexer.MAX_NOTICES)) :
    Runs Num (some (least c' 1000)) (@ite (Aeneas.Std.Result Aeneas.Std.Usize)
      (c > katlang_kernel.lexer.MAX_NOTICES) i (.ok katlang_kernel.lexer.MAX_NOTICES) (.ok c)) := by
  intro a' e
  cases e
  have max : katlang_kernel.lexer.MAX_NOTICES.val = 1000 := by simp [katlang_kernel.lexer.MAX_NOTICES]
  have h : c.val = c' := h
  by_cases k : c > katlang_kernel.lexer.MAX_NOTICES
  · refine ⟨_,ite_eq_left k,?_⟩
    have : katlang_kernel.lexer.MAX_NOTICES.val < c.val := k
    change katlang_kernel.lexer.MAX_NOTICES.val = _
    rw [least_eq]; omega
  · refine ⟨_,ite_eq_right k,?_⟩
    have : ¬ katlang_kernel.lexer.MAX_NOTICES.val < c.val := k
    change c.val = _
    rw [least_eq]; omega

namespace Write

/-- A term in both readings, and the proof that they are related. -/
structure Tr where
  c : Expr
  s : Expr
  p : Expr
  deriving Inhabited

/-- A type in both readings, and the relation. -/
structure Ty where
  c : Expr
  s : Expr
  r : Expr
  deriving Inhabited

structure Var where
  nm : Name
  t : Tr
  cty : Expr
  sty : Expr
  pty : Expr
  sort : Bool
  str : Option (Name × Array Expr)
  deriving Inhabited

structure Ctx where
  ts : Array Tr := #[]
  ss : Array Expr := #[]

structure State where
  vars : Array Var := #[]
  index : Std.HashMap FVarId Nat := {}
  opened : Std.HashMap Nat (Array Nat) := {}
  parts : Nat := 0
  self : Name := .anonymous
  loop : Option Tr := none
  count : Nat := 0
  types : Std.HashMap Expr Ty := {}
  holes : Array (Name × MessageData) := #[]
  written : Nat := 0

abbrev M := StateRefT State MetaM
abbrev Go := Ctx → Expr → Option Expr → M Tr

def Ctx.push (Γ : Ctx) (t : Tr) : Ctx := ⟨Γ.ts.push t,Γ.ss.push t.s⟩
def Ctx.src (Γ : Ctx) (e : Expr) : Expr := if e.hasLooseBVars then e.instantiateRev Γ.ss else e
def Ctx.var (Γ : Ctx) (i : Nat) : Tr := Γ.ts[Γ.ts.size - 1 - i]!

def Tr.all (t : Tr) : Array Expr := #[t.c,t.s,t.p]
def Ty.all (t : Ty) : Array Expr := #[t.c,t.s,t.r]
def flat (ts : Array Tr) : Array Expr := ts.flatMap Tr.all
def flatTy (ts : Array Ty) : Array Expr := ts.flatMap Ty.all

def type0 : Expr := .sort (.succ .zero)
def optionOf (e : Expr) : Expr := .app (.const ``Option [.zero]) e
def noneOf (e : Expr) : Expr := .app (.const ``Option.none [.zero]) e
def someOf (t e : Expr) : Expr := mkApp2 (.const ``Option.some [.zero]) t e
def eqOf (t : Expr) : Expr := .app (.const ``Eq [.succ .zero]) t
def reflOf (t e : Expr) : Expr := mkApp2 (.const ``Eq.refl [.succ .zero]) t e
def konst (t b : Expr) : Expr := .lam `x t b .default

def copyName (n : Name) : Name :=
  `KernelRuns ++ ((n.replacePrefix `katlang_kernel .anonymous).replacePrefix `Aeneas.Std .anonymous).replacePrefix
    `RustM4.SourceRuns .anonymous
def sameName (n : Name) : Name := .str (copyName n) "same"

/-- Binders over free variables with their types. -/
def lams (vs : Array (Expr × Expr)) (b : Expr) : Expr := Id.run do
  let xs := vs.map Prod.fst
  let mut b := b.abstract xs
  for i in [0:vs.size] do
    let j := vs.size - 1 - i
    b := .lam `x (vs[j]!.2.abstractRange j xs) b .default
  return b
def pis (vs : Array (Expr × Expr)) (b : Expr) : Expr := Id.run do
  let xs := vs.map Prod.fst
  let mut b := b.abstract xs
  for i in [0:vs.size] do
    let j := vs.size - 1 - i
    b := .forallE `x (vs[j]!.2.abstractRange j xs) b .default
  return b

def Var.cs (v : Var) : Array (Expr × Expr) := #[(v.t.c,v.cty)]
def Var.ss (v : Var) : Array (Expr × Expr) := if v.t.s.isFVar then #[(v.t.s,v.sty)] else #[]
def Var.ps (v : Var) : Array (Expr × Expr) := v.cs ++ v.ss ++ #[(v.t.p,v.pty)]

/-! ### Relations of the library -/

def libRel : Name → Option Name
  | ``Option => some ``Opt
  | ``Prod => some ``Pair
  | ``Aeneas.Std.core.result.Result => some ``Sum
  | ``Aeneas.Std.core.ops.range.Range => some ``Span
  | ``List => some ``Items
  | _ => none

/-- Name of the copied inductive type. -/
def indCopy (D : Name) : Name := if (libRel D).isSome then D else copyName D
def indRel (D : Name) : Name := (libRel D).getD (sameName D)
def ctorCopy (D c : Name) : Name := if (libRel D).isSome then c else c.replacePrefix D (copyName D)
def ctorRel (D c : Name) : Name := c.replacePrefix D (indRel D)

def isEnum (env : Environment) (D : Name) : Bool :=
  match env.find? D with
  | some (.inductInfo i) => i.numParams == 0 && i.numIndices == 0 && !i.isRec && i.ctors.all fun c =>
      match env.find? c with
      | some (.ctorInfo c) => c.numFields == 0
      | _ => false
  | _ => false

def level0 (n : Name) : Level := if n.getRoot == ``PUnit then .succ .zero else .zero
def levels0 (n : Name) : M (List Level) := do
  return (← getConstInfo n).levelParams.map fun _ => level0 n
def const0 (n : Name) : M Expr := do return .const n (← levels0 n)

/-- The recursor of `D` with values in `Type`. -/
def rec1 (D : Name) : M Expr := do
  let r := mkRecName D
  match (← getConstInfo r).levelParams with
  | [] => throwError "no elimination {D}"
  | _ :: l => return .const r (.succ .zero :: l.map fun _ => level0 D)

/-- The recursor of `D` for proofs. -/
def rec0 (D : Name) : M Expr := do
  let r := mkRecName D
  match (← getConstInfo r).levelParams with
  | [] => throwError "no elimination {D}"
  | _ :: l => return .const r (.zero :: l.map fun _ => level0 D)

def addDef (n : Name) (t v : Expr) : M Unit := do
  let env ← getEnv
  addDecl (.defnDecl { «name» := n, levelParams := [], type := t, value := v,
                       hints := .regular (getMaxHeight env v + 1), safety := .safe })
def addThm (n : Name) (t v : Expr) : M Unit :=
  addDecl (.thmDecl { «name» := n, levelParams := [], type := t, value := v })

/-! ### Variables -/

def freshId (k : Nat) (w : String) : Expr := .fvar ⟨.num (.str .anonymous w) k⟩

def addVar (v : Var) : M Nat := do
  let s ← get
  let k := s.vars.size
  let mut ix := s.index
  for e in v.t.all do if let .fvar i := e then ix := ix.insert i k
  set { s with vars := s.vars.push v, index := ix, count := s.count + 1 }
  return k

def strOf (e : Expr) : M (Option (Name × Array Expr)) := do
  let .const D _ := e.getAppFn | return none
  let env ← getEnv
  let some (.inductInfo i) := env.find? D | return none
  unless i.ctors.length == 1 && i.numIndices == 0 && !i.isRec && !isEnum env D do return none
  let some (.inductInfo _) := env.find? (indRel D) | return none
  return some (D,e.getAppArgs)

def fresh (nm : Name) (τ : Ty) (canOpen : Bool) : M Nat := do
  let k := (← get).count
  let c := freshId k "c"; let s := freshId k "s"; let p := freshId k "p"
  let str ← if canOpen then strOf τ.s else pure none
  addVar { nm, t := ⟨c,s,p⟩, cty := τ.c, sty := τ.s, pty := mkApp2 τ.r c s, sort := false, str }

def freshSort (nm : Name) : M Nat := do
  let k := (← get).count
  let c := freshId k "c"; let s := freshId k "s"; let p := freshId k "p"
  let pty := .forallE `x c (.forallE `y s (.sort .zero) .default) .default
  addVar { nm, t := ⟨c,s,p⟩, cty := type0, sty := type0, pty, sort := true, str := none }

def getVar (k : Nat) : M Var := return (← get).vars[k]!

/-! ### Types -/

def mapsOf (e : Expr) (a b : Ty) : Ty :=
  { c := .forallE `a a.c b.c .default, s := e,
    r := mkAppN (.const ``Maps []) #[a.c,a.s,b.c,b.s,a.r,b.r] }

def ofInd (D : Name) (e : Expr) (ps : Array Ty) : M Ty := do
  let c ← const0 (indCopy D)
  let r ← const0 (indRel D)
  return { c := mkAppN c (ps.map (·.c)), s := e, r := mkAppN r (flatTy ps) }

/-- Write the copy of an inductive type and its relation. -/
def writeType (go : Expr → M Ty) (D : Name) (i : InductiveVal) : M Unit := do
  if i.isRec || i.numIndices > 0 || i.numNested > 0 then throwError "unsupported type {D}"
  let saved ← get
  let mut ps : Array Var := #[]
  for _ in [0:i.numParams] do ps := ps.push (← getVar (← freshSort `T))
  let D' := copyName D
  let S := sameName D
  let pc := ps.flatMap Var.cs
  let pp := ps.flatMap Var.ps
  let Dc := mkAppN (.const D' []) (ps.map (·.t.c))
  let Ds := mkAppN (← const0 D) (ps.map (·.t.s))
  let Rel := mkAppN (.const S []) (flat (ps.map (·.t)))
  let mut cs : List Constructor := []
  let mut rs : List Constructor := []
  for c in i.ctors do
    let ci ← getConstInfoCtor c
    let mut t := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
    for p in ps do t := t.bindingBody!.instantiate1 p.t.s
    let mut fs : Array Var := #[]
    for _ in [0:ci.numFields] do
      let .forallE n a b _ := t | throwError "constructor {c}"
      let τ ← go a
      let v ← getVar (← fresh n τ false)
      fs := fs.push v
      t := b.instantiate1 v.t.s
    let cc := mkAppN (mkAppN (.const (ctorCopy D c) []) (ps.map (·.t.c))) (fs.map (·.t.c))
    let sc := mkAppN (mkAppN (← const0 c) (ps.map (·.t.s))) (fs.map (·.t.s))
    cs := ⟨ctorCopy D c,pis (pc ++ fs.flatMap Var.cs) Dc⟩ :: cs
    rs := ⟨ctorRel D c,pis (pp ++ fs.flatMap Var.ps) (mkApp2 Rel cc sc)⟩ :: rs
  addDecl (.inductDecl [] i.numParams [⟨D',pis pc type0,cs.reverse⟩] false)
  compileDecls #[D']
  addDecl (.inductDecl [] (3 * i.numParams)
    [⟨S,pis pp (.forallE `x Dc (.forallE `y Ds (.sort .zero) .default) .default),rs.reverse⟩] false)
  modify fun s => { s with vars := saved.vars, index := saved.index, opened := saved.opened }

/-- Library structures that are copied like kernel types. -/
def copied : Name → Bool
  | ``Aeneas.Std.core.clone.Clone | ``Aeneas.Std.core.marker.Copy => true
  | _ => false

/-- Functions that are copied: the extracted kernel and the checks on its results. -/
def isSource (env : Environment) (n : Name) : Bool :=
  if (`RustM4.SourceRuns.Look).isPrefixOf n then true else
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]! == `Generated.KatlangKernel
  | none => false

def tyStep (go : Expr → M Ty) (e : Expr) : M Ty := do
  match e with
  | .mdata _ e => go e
  | .fvar id =>
    let some k := (← get).index[id]? | throwError "unknown type variable"
    let v ← getVar k
    return ⟨v.t.c,v.t.s,v.t.p⟩
  | .forallE _ a b _ => return mapsOf e (← go a) (← go b)
  | _ =>
    let .const n ls := e.getAppFn | throwError "unsupported type {e}"
    let args := e.getAppArgs
    let env ← getEnv
    match n with
    | ``Aeneas.Std.Result =>
      let a ← go args[0]!
      return { c := optionOf a.c, s := e, r := mkAppN (.const ``Runs []) #[a.c,a.s,a.r] }
    | ``Aeneas.Std.UScalar => return { c := .const ``Nat [], s := e, r := .app (.const ``Num []) args[0]! }
    | ``Aeneas.Std.alloc.vec.Vec =>
      let a ← go args[0]!
      return { c := .app (.const ``Vect []) a.c, s := e, r := mkAppN (.const ``Vec []) #[a.c,a.s,a.r] }
    | ``Aeneas.Std.Slice =>
      let a ← go args[0]!
      return { c := .app (.const ``Vect []) a.c, s := e, r := mkAppN (.const ``Slc []) #[a.c,a.s,a.r] }
    | ``Aeneas.Std.Array =>
      let a ← go args[0]!
      return { c := .app (.const ``Vect []) a.c, s := e, r := mkAppN (.const ``Arr []) #[a.c,a.s,a.r,args[1]!] }
    | ``Aeneas.Std.core.slice.iter.Iter =>
      let a ← go args[0]!
      return { c := .app (.const ``List [.zero]) a.c, s := e,
               r := mkAppN (.const ``Rest []) #[a.c,a.s,a.r] }
    | ``Aeneas.Std.core.iter.adapters.enumerate.Enumerate =>
      let a ← go args[0]!
      return { c := mkApp2 (.const ``Prod [.zero,.zero]) a.c (.const ``Nat []), s := e,
               r := mkAppN (.const ``Counted []) #[a.c,a.s,a.r] }
    | ``Nat => return { c := e, s := e, r := eqOf e }
    | _ =>
      if (libRel n).isSome then return ← ofInd n e (← args.mapM go)
      match env.find? n with
      | some (.inductInfo i) =>
        if isEnum env n then return { c := e, s := e, r := eqOf e }
        unless env.contains (sameName n) do
          unless isSource env n || copied n do throwError "unsupported library type {n}"
          writeType go n i
        ofInd n e (← args.mapM go)
      | some (.defnInfo d) =>
        let v := (d.value.instantiateLevelParams d.levelParams ls).beta args
        return { ← go v with s := e }
      | _ => throwError "unsupported type {e}"

def tyN : Nat → Expr → M Ty
  | 0, _ => throwError "type too deep"
  | .succ n, e => do
    if e.hasFVar then tyStep (tyN n) e
    else
      if let some t := (← get).types[e]? then return t
      let t ← tyStep (tyN n) e
      modify fun s => { s with types := s.types.insert e t }
      return t

def ty (e : Expr) : M Ty := tyN 200 e

/-- Unfold names of types until a type constructor shows. -/
def headType : Nat → Expr → M Expr
  | 0, e => return e
  | .succ n, e => do
    match e with
    | .mdata _ e => headType n e
    | _ =>
      let .const c ls := e.getAppFn | return e
      match (← getEnv).find? c with
      | some (.defnInfo d) => headType n ((d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs)
      | _ => return e

/-! ### Opening structures -/

def fieldTypes (D : Name) (ps : Array Expr) : M (Array (Name × Expr)) := do
  let i ← getConstInfoInduct D
  let c ← getConstInfoCtor i.ctors.head!
  let mut t := c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero)
  for p in ps do t := t.bindingBody!.instantiate1 p
  let mut r := #[]
  for _ in [0:c.numFields] do
    let .forallE n a b _ := t | throwError "constructor of {D}"
    if b.hasLooseBVars then throwError "dependent constructor of {D}"
    r := r.push (n,a)
    t := b
  return r

def openVar (k : Nat) : M (Array Nat) := do
  if let some fs := (← get).opened[k]? then return fs
  let v ← getVar k
  let some (D,ps) := v.str | throwError "cannot open"
  let mut fs := #[]
  for (n,a) in ← fieldTypes D ps do
    fs := fs.push (← fresh n (← ty a) true)
  modify fun s => { s with opened := s.opened.insert k fs }
  return fs

/-- Recursors of the copy, the source and the relation. `ms` are the cases in all readings. -/
def eliminate (D : Name) (ps : Array Ty) (τ : Ty) (ms : Array Tr) (x : Tr) : M Tr := do
  let r' ← rec1 (indCopy D)
  let r ← rec1 D
  let q ← const0 (mkRecName (indRel D))
  let Dc := mkAppN (← const0 (indCopy D)) (ps.map (·.c))
  let Ds := mkAppN (← const0 D) (ps.map (·.s))
  let R := mkAppN (← const0 (indRel D)) (flatTy ps)
  let c (a : Expr) := .app (mkAppN r' (ps.map (·.c) ++ #[konst Dc τ.c] ++ ms.map (·.c))) a
  let s (a : Expr) := .app (mkAppN r (ps.map (·.s) ++ #[konst Ds τ.s] ++ ms.map (·.s))) a
  let motive := Expr.lam `x Dc (.lam `y Ds (.lam `h (mkApp2 R (.bvar 1) (.bvar 0))
    (mkApp2 τ.r (c (.bvar 2)) (s (.bvar 1))) .default) .default) .default
  return { c := c x.c, s := s x.s,
           p := mkAppN q (flatTy ps ++ #[motive] ++ ms.map (·.p) ++ x.all) }

/-- Bind variables of a case. -/
def bindVars (vs : Array Var) (r : Tr) : Tr :=
  { c := lams (vs.flatMap Var.cs) r.c, s := lams (vs.flatMap Var.ss) r.s, p := lams (vs.flatMap Var.ps) r.p }

def closeN : Nat → Nat → Tr → Ty → M Tr
  | 0, _, _, _ => throwError "structure too deep"
  | .succ n, k, r, τ => do
    let some fs := (← get).opened[k]? | return r
    let mut r := r
    for f in fs.reverse do r ← closeN n f r τ
    let v ← getVar k
    let some (D,ps) := v.str | throwError "cannot close"
    let ps ← ps.mapM ty
    let vs ← fs.mapM getVar
    let i ← getConstInfoInduct D
    let ctor := i.ctors.head!
    let xs := vs.map (·.t)
    let c := mkAppN (mkAppN (← const0 (ctorCopy D ctor)) (ps.map (·.c))) (xs.map (·.c))
    let s := mkAppN (mkAppN (← const0 ctor) (ps.map (·.s))) (xs.map (·.s))
    let p := mkAppN (mkAppN (← const0 (ctorRel D ctor)) (flatTy ps)) (flat xs)
    let old := v.t.all; let new := #[c,s,p]
    let f (e : Expr) := e.replaceFVars old new
    let m := bindVars vs ⟨f r.c,f r.s,f r.p⟩
    eliminate D ps τ #[m] v.t

def close (k : Nat) (r : Tr) (want : Option Expr) : M Tr := do
  if (← get).opened.contains k then
    let some w := want | throwError "opened without a type"
    closeN 50 k r (← ty w)
  else return r

/-! ### Parts -/

/-- A statement above this size gets its own definitions. -/
def partSize : Nat := 40

/-- Give a long statement its own definitions and theorem. -/
def lift (r : Tr) (τ : Ty) : M Tr := do
  let s ← get
  let used := (collectFVars (collectFVars (collectFVars {} r.p) r.c) r.s).fvarSet
  let mut is : Std.TreeSet Nat := {}
  for i in used do
    let some k := s.index[i]? | throwError "unknown variable"
    is := is.insert k
  for h : k in [0:s.vars.size] do if s.vars[k].sort then is := is.insert k
  let vs := is.toArray.map fun k => s.vars[k]!
  let n := s.parts + 1
  set { s with parts := n }
  let base := copyName s.self
  let cn := Name.str base s!"part_{n}"; let sn := Name.str base s!"from_{n}"; let pn := Name.str base s!"same_{n}"
  let cs := vs.flatMap Var.cs; let ss := vs.flatMap Var.ss; let ps := vs.flatMap Var.ps
  addDef cn (pis cs τ.c) (lams cs r.c)
  addDef sn (pis ss τ.s) (lams ss r.s)
  let c := mkAppN (.const cn []) (cs.map (·.1)); let s := mkAppN (.const sn []) (ss.map (·.1))
  addThm pn (pis ps (mkApp2 τ.r c s)) (lams ps r.p)
  return ⟨c,s,mkAppN (.const pn []) (ps.map (·.1))⟩

def body (go : Go) (Γ : Ctx) (e : Expr) (want : Option Expr) : M Tr := do
  let r ← go Γ e want
  if let some w := want then
    if w.isAppOf ``Aeneas.Std.Result && r.c.sizeWithoutSharing > partSize then
      return ← lift r (← ty w)
  return r

/-! ### Terms -/

def isAtom (e : Expr) : Bool := e.isFVar || e.isConst || e.isRawNatLit

/-- Apply related functions to related arguments. -/
def applyTr (f : Tr) (ys : Array Tr) : Tr :=
  ys.foldl (fun f a => ⟨.app f.c a.c,.app f.s a.s,mkAppN f.p a.all⟩) f

/-- Use a theorem: its conclusion names both readings. -/
def via (thm : Name) (xs : Array Expr) : M Tr := do
  let mut t := (← getConstInfo thm).type
  for _ in xs do
    let .forallE _ _ b _ := t | throwError "arity of {thm}"
    t := b
  let .app (.app _ c) s := t.instantiateRev xs | throwError "conclusion of {thm}"
  return ⟨c.headBeta,s,mkAppN (.const thm []) xs⟩

/-- Rebuild a term of the source from the readings of its parts. -/
def normN (go : Go) (Γ : Ctx) : Nat → Expr → M Expr
  | 0, e => return Γ.src e
  | .succ n, e => do
    if !e.hasLooseBVars then return e
    match e with
    | .bvar i => return (Γ.var i).s
    | .app .. =>
      let f := e.getAppFn
      if let .const c _ := f then
        if ((← getEnv).getProjectionFnInfo? c).isSome then return (← go Γ e none).s
      return mkAppN (← normN go Γ n f) (← e.getAppArgs.mapM (normN go Γ n))
    | _ => return Γ.src e

inductive Sel
  | ty (i : Nat)
  | val (i : Nat)
  | raw (i : Nat)

def select (go : Go) (Γ : Ctx) (args : Array Expr) (l : List Sel) : M (Array Expr) := do
  let mut r := #[]
  for x in l do
    match x with
    | .ty i => r := r ++ (← ty (Γ.src args[i]!)).all
    | .val i => r := r ++ (← go Γ args[i]! none).all
    | .raw i => r := r.push (Γ.src args[i]!)
  return r

def headIs (e : Expr) (n : Name) : Bool := e.getAppFn.isConstOf n

def prim (n : Name) (a : Array Expr) : Option (Name × List Sel) :=
  match n with
  | ``Aeneas.Std.core.option.Option.is_some => some (``isSome_same,[.ty 0,.val 1])
  | ``Aeneas.Std.core.option.Option.is_none => some (``isNone_same,[.ty 0,.val 1])
  | ``Aeneas.Std.core.mem.replace => some (``replace_same,[.ty 0,.val 1,.val 2])
  | ``Aeneas.Std.alloc.vec.Vec.new => some (``vec_new,[.ty 0])
  | ``Aeneas.Std.alloc.vec.Vec.with_capacity => some (``vec_with,[.ty 0,.val 1])
  | ``Aeneas.Std.alloc.vec.Vec.len => some (``vec_len,[.ty 0,.val 1])
  | ``Aeneas.Std.alloc.vec.Vec.is_empty => some (``vec_isEmpty,[.ty 0,.val 1])
  | ``Aeneas.Std.alloc.vec.Vec.deref => some (``vec_deref,[.ty 0,.val 1])
  | ``Aeneas.Std.alloc.vec.Vec.deref_mut => some (``vec_derefMut,[.ty 0,.val 1])
  | ``Aeneas.Std.alloc.vec.Vec.push => some (``vec_push,[.ty 0,.val 1,.val 2])
  | ``Aeneas.Std.Slice.len => some (``slice_len,[.ty 0,.val 1])
  | ``Aeneas.Std.core.slice.Slice.is_empty => some (``slice_isEmpty,[.ty 0,.val 1])
  | ``Aeneas.Std.core.slice.Slice.get =>
    if headIs a[3]! ``Aeneas.Std.core.slice.index.SliceIndexUsizeSlice then some (``slice_get,[.ty 0,.val 4,.val 5])
    else if headIs a[3]! ``Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice then
      some (``slice_cut,[.ty 0,.val 4,.val 5])
    else none
  | ``Aeneas.Std.core.slice.Slice.get_mut =>
    if headIs a[3]! ``Aeneas.Std.core.slice.index.SliceIndexUsizeSlice then some (``slice_getMut,[.ty 0,.val 4,.val 5])
    else none
  | ``Aeneas.Std.core.slice.Slice.iter => some (``slice_iter,[.ty 0,.val 1])
  | ``Aeneas.Std.SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter =>
    some (``slice_into,[.ty 0,.val 1])
  | ``Aeneas.Std.core.slice.iter.IteratorSliceIter.next => some (``iter_next,[.ty 0,.val 1])
  | ``Aeneas.Std.core.iter.traits.iterator.Iterator.enumerate.trait_default =>
    some (``iter_enumerate,[.raw 1,.ty 0,.val 3,.raw 2])
  | ``Aeneas.Std.core.iter.adapters.enumerate.IteratorEnumerate.next =>
    if headIs a[2]! ``Aeneas.Std.core.iter.traits.iterator.IteratorSliceIter then some (``iter_nextCounted,[.ty 1,.val 3])
    else none
  | ``Aeneas.Std.Array.to_slice => some (``array_slice,[.ty 0,.raw 1,.val 2])
  | ``Aeneas.Std.Array.empty => some (``array_empty,[.ty 0])
  | ``Aeneas.Std.Array.make => some (``array_make,[.ty 0,.raw 1,.val 2,.raw 3])
  | ``Aeneas.Std.core.num.Usize.saturating_sub => some (``usize_satSub,[.val 0,.val 1])
  | ``Aeneas.Std.core.num.U16.saturating_sub => some (``u16_satSub,[.val 0,.val 1])
  | ``Aeneas.Std.core.num.U64.saturating_sub => some (``u64_satSub,[.val 0,.val 1])
  | ``Aeneas.Std.U128.checked_mul => some (``u128_checkedMul,[.val 0,.val 1])
  | ``Aeneas.Std.U128.checked_add => some (``u128_checkedAdd,[.val 0,.val 1])
  | ``Aeneas.Std.U64.checked_add => some (``u64_checkedAdd,[.val 0,.val 1])
  | ``Aeneas.Std.core.convert.num.FromUsizeU8.from => some (``from_u8,[.val 0])
  | ``Aeneas.Std.core.convert.num.FromUsizeU16.from => some (``from_u16,[.val 0])
  | ``Aeneas.Std.core.convert.num.FromU16U8.from => some (``from_u16u8,[.val 0])
  | ``Aeneas.Std.core.convert.num.FromU128U16.from => some (``from_u128u16,[.val 0])
  | ``Aeneas.Std.core.num.U128.is_multiple_of => some (``u128_multiple,[.val 0,.val 1])
  | ``Aeneas.Std.core.slice.cmp.PartialEqSlice.eq =>
    if a[2]!.isConstOf ``Aeneas.Std.core.cmp.PartialEqU16 then some (``text_same,[.val 3,.val 4]) else none
  | ``Aeneas.Std.UScalar.val => some (``val_same,[.raw 0,.val 1])
  | ``Bool.and => some (``bool_and,[.val 0,.val 1])
  | ``Bool.or => some (``bool_or,[.val 0,.val 1])
  | ``Bool.not => some (``bool_not,[.val 0])
  | _ => none

/-- Pure steps whose copy can stop. -/
def liftPrim (n : Name) (a : Array Expr) : Option (Name × List Sel) :=
  match n with
  | ``Aeneas.Std.core.num.Usize.saturating_add => some (``usize_satAdd,[.val 0,.val 1])
  | ``Aeneas.Std.Usize.checked_mul => some (``usize_checkedMul,[.val 0,.val 1])
  | ``Aeneas.Std.Usize.checked_add => some (``usize_checkedAdd,[.val 0,.val 1])
  | ``Aeneas.Std.UScalar.cast =>
    if a[1]!.isConstOf ``Aeneas.Std.UScalarTy.U8 then some (``cast_u8,[.raw 0,.val 2])
    else if a[1]!.isConstOf ``Aeneas.Std.UScalarTy.U16 then some (``cast_u16,[.raw 0,.val 2])
    else if a[1]!.isConstOf ``Aeneas.Std.UScalarTy.U64 then some (``cast_u64,[.raw 0,.val 2])
    else if a[1]!.isConstOf ``Aeneas.Std.UScalarTy.U128 then some (``cast_u128,[.raw 0,.val 2])
    else none
  | _ => none

def viaTest (thm : Name) (xs : Array Expr) : M Tr := do
  let r ← via thm xs
  let #[_,b,_] := r.c.getAppArgs | throwError "test {thm}"
  return { r with c := b }

def beq (a b : Expr) : Expr := mkApp2 (.const ``Nat.beq []) a b

/-- The test for a proposition: the copy, the source and the equivalence. -/
def condN (go : Go) (Γ : Ctx) : Nat → Expr → M Tr
  | 0, _ => throwError "condition too deep"
  | .succ n, e => do
    let two (thm : Name) (α a b : Expr) : M Tr := do
      let α ← headType 20 (Γ.src α)
      unless headIs α ``Aeneas.Std.UScalar do throwError "order on {α}"
      let a ← go Γ a none; let b ← go Γ b none
      viaTest thm (#[α.appArg!] ++ a.all ++ b.all)
    match e.getAppFn, e.getAppArgs with
    | .const ``Eq _, #[α,a,b] =>
      let α ← headType 20 (Γ.src α)
      let a ← go Γ a none
      if α.isConstOf ``Bool then
        if b.isConstOf ``Bool.true then return ← viaTest ``test_true a.all
        if b.isConstOf ``Bool.false then return ← viaTest ``test_false a.all
        let b ← go Γ b none
        return ← viaTest ``test_bools #[a.c,a.s,b.c,b.s,a.p,b.p]
      if headIs α ``BitVec then
        let w := α.appArg!
        unless headIs w ``Aeneas.Std.UScalarTy.numBits do throwError "width {w}"
        unless headIs b ``BitVec.ofNat do throwError "bits {b}"
        let some m := b.appArg!.nat? | throwError "bits {b}"
        let m := mkRawNatLit m
        let bound := mkApp3 (.const ``Nat.le_of_ble_eq_true []) (.app (.const ``Nat.succ []) m)
          (← mkAppM ``HPow.hPow #[mkNatLit 2,w]) (reflOf (.const ``Bool []) (.const ``Bool.true []))
        return ← viaTest ``test_bits (#[w.appArg!] ++ a.all ++ #[m,bound])
      let b ← go Γ b none
      if α.isConstOf ``Nat then return ← viaTest ``test_nat #[a.c,a.s,b.c,b.s,a.p,b.p]
      if headIs α ``Aeneas.Std.UScalar then return ← viaTest ``test_eq (#[α.appArg!] ++ a.all ++ b.all)
      throwError "equality on {α}"
    | .const ``LT.lt _, #[α,_,a,b] => two ``test_lt α a b
    | .const ``GT.gt _, #[α,_,a,b] => two ``test_gt α a b
    | .const ``LE.le _, #[α,_,a,b] => two ``test_le α a b
    | .const ``GE.ge _, #[α,_,a,b] => two ``test_ge α a b
    | .const ``Not _, #[a] =>
      let a ← condN go Γ n a
      viaTest ``test_not a.all
    | _, _ => throwError "condition {Γ.src e}"

def cond (go : Go) (Γ : Ctx) (e : Expr) : M Tr := condN go Γ 20 e

/-- One case of a match: bind its fields. -/
def altN (go : Go) (want : Expr) : Nat → Ctx → Array Expr → Expr → Array Nat → M Tr
  | n, Γ, ys, e, ks => do
    match n with
    | 0 =>
      let mut r ← body go Γ e (some want)
      for k in ks.reverse do r ← close k r (some want)
      return bindVars (← ks.mapM getVar) r
    | .succ n =>
      let a := ys[ks.size]!
      let k ← fresh `x (← ty a) true
      let e := match e with
        | .lam _ _ b _ => b
        | e => .app (e.liftLooseBVars 0 1) (.bvar 0)
      altN go want n (Γ.push (← getVar k).t) ys e (ks.push k)

def isRelCtor (D : Name) (p : Expr) : M (Option (Nat × Array Expr)) := do
  let .const c _ := p.getAppFn | return none
  let i ← getConstInfoInduct D
  let mut k := 0
  for d in i.ctors do
    if ctorRel D d == c then
      let ci ← getConstInfoCtor d
      if p.getAppNumArgs == 3 * (i.numParams + ci.numFields) then return some (k,p.getAppArgs)
    k := k + 1
  return none

def triplesFrom (ys : Array Expr) (start : Nat) : Array Tr := Id.run do
  let mut r := #[]
  for i in [0:(ys.size - start) / 3] do
    r := r.push ⟨ys[start + 3 * i]!,ys[start + 3 * i + 1]!,ys[start + 3 * i + 2]!⟩
  return r

def matchOn (go : Go) (Γ : Ctx) (D : Name) (i : InductiveVal) (args : Array Expr) (want : Option Expr) :
    M Tr := do
  let np := i.numParams
  let motive := args[np]!
  let major := args[np + 1]!
  let alts := args.extract (np + 2) args.size
  unless alts.size == i.ctors.length do throwError "match on {D} with extra arguments"
  let want ← match want with
    | some w => pure w
    | none =>
      let b := (Expr.app motive major).headBeta
      if b.hasLooseBVars then pure (Γ.src b) else pure b
  let τ ← ty want
  let x ← go Γ major none
  if D == ``Aeneas.Std.UScalar then
    -- a match on numbers: the bits are read through the number
    let t := Γ.src args[0]!
    let k := (← get).count
    let c := freshId k "c"; let s := freshId k "s"; let p := freshId k "p"
    let bits := Expr.app (.const ``BitVec []) (.app (.const ``Aeneas.Std.UScalarTy.numBits []) t)
    let mk (b : Expr) := mkApp2 (.const ``Aeneas.Std.UScalar.mk []) t b
    let v : Var := { nm := `b, t := ⟨c,s,p⟩, cty := .const ``Nat [], sty := bits,
                     pty := mkApp3 (.const ``Num []) t c (mk s), sort := false, str := none }
    discard <| addVar v
    let e := match alts[0]! with
      | .lam _ _ b _ => b
      | e => .app (e.liftLooseBVars 0 1) (.bvar 0)
    let r ← go (Γ.push v.t) e (some want)
    let f := bindVars #[v] r
    let rc := mkAppN (← rec1 ``Aeneas.Std.UScalar) #[t,konst (.app (.const ``Aeneas.Std.UScalar []) t) τ.s,f.s,x.s]
    return ⟨(Expr.app f.c x.c).headBeta,rc,
      mkAppN (.const ``step_scalar []) (#[τ.c,τ.s,τ.r,t] ++ x.all ++ #[f.c,f.s,f.p])⟩
  let ps ← (args.extract 0 np).mapM fun a => ty (Γ.src a)
  if isEnum (← getEnv) D then
    let ms ← alts.mapM fun a => altN go want 0 Γ #[] a #[]
    let r ← rec1 D
    let Dt ← const0 D
    let c (a : Expr) := Expr.app (mkAppN r (#[konst Dt τ.c] ++ ms.map (·.c))) a
    let s (a : Expr) := Expr.app (mkAppN r (#[konst Dt τ.s] ++ ms.map (·.s))) a
    let y := Expr.bvar 0
    let q ← rec0 D
    let t := Expr.lam `y Dt (.app (mkAppN q (#[Expr.lam `y Dt (mkApp2 τ.r (c y) (s y)) .default] ++
      ms.map (·.p))) y) .default
    return ⟨c x.c,s x.s,mkAppN (.const ``step_same []) (#[τ.c,τ.s,τ.r,Dt] ++ x.all ++
      #[.lam `y Dt (c y) .default,.lam `y Dt (s y) .default,t])⟩
  if let some (j,ys) ← isRelCtor D x.p then
    let xs := triplesFrom ys (3 * np)
    let mut e := alts[j]!
    let mut Γ' := Γ
    for x in xs do
      e := match e with
        | .lam _ _ b _ => b
        | e => .app (e.liftLooseBVars 0 1) (.bvar 0)
      Γ' := Γ'.push x
    return ← body go Γ' e (some want)
  let mut ms := #[]
  for h : j in [0:i.ctors.length] do
    let ci ← getConstInfoCtor i.ctors[j]
    let mut t := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
    for p in ps do t := t.bindingBody!.instantiate1 p.s
    let mut ys := #[]
    for _ in [0:ci.numFields] do
      let .forallE _ a b _ := t | throwError "constructor"
      if b.hasLooseBVars then throwError "dependent constructor"
      ys := ys.push a; t := b
    ms := ms.push (← altN go want ci.numFields Γ ys alts[j]! #[])
  eliminate D ps τ ms x

/-- Arguments of a function by its type. -/
def argTriples (go : Go) (Γ : Ctx) (t : Expr) (args : Array Expr) : M (Array Tr) := do
  let mut t := t
  let mut r := #[]
  let mut ss := #[]
  for a in args do
    let (d,b) := match t with
      | .forallE _ d b _ => (some d,b)
      | _ => (none,t)
    if d.any (·.isSort) then
      let τ ← ty (Γ.src a)
      r := r.push ⟨τ.c,τ.s,τ.r⟩
      ss := ss.push τ.s
    else
      let x ← go Γ a (d.map (·.instantiateRev ss))
      r := r.push x
      ss := ss.push x.s
    t := b
  return r

def ctorApp (go : Go) (Γ : Ctx) (c : ConstructorVal) (e : Expr) (args : Array Expr) : M Tr := do
  let env ← getEnv
  let D := c.induct
  if isEnum env D then return ⟨e,e,reflOf (.const D (← levels0 D)) e⟩
  if let some (.inductInfo _) := env.find? (indRel D) then pure ()
  else unless isSource env D || copied D || (libRel D).isSome do throwError "constructor {c.name}"
  let ts ← argTriples go Γ (c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero)) args
  -- the relation exists once the type was read
  if (libRel D).isNone then
    discard <| ty (mkAppN (← const0 D) ((ts.extract 0 c.numParams).map (·.s)))
  let env ← getEnv
  unless env.contains (ctorRel D c.name) do throwError "constructor {c.name} of a special type"
  return ⟨mkAppN (← const0 (ctorCopy D c.name)) (ts.map (·.c)),mkAppN (← const0 c.name) (ts.map (·.s)),
    mkAppN (← const0 (ctorRel D c.name)) (flat ts)⟩

/-- `{x with f := v}` on a type with a written copy. -/
def update (go : Go) (Γ : Ctx) (c : ConstructorVal) (args : Array Expr) : M (Option Tr) := do
  let env ← getEnv
  let D := c.induct
  if c.numParams != 0 || !env.contains (sameName D) || env.contains (ctorRel D c.name) then return none
  let some info := getStructureInfo? env D | return none
  let mut base := none
  let mut changed := #[]
  for h : i in [0:args.size] do
    let a := args[i]
    let f := D ++ info.fieldNames[i]!
    if a.isAppOfArity f 1 then
      match base with
      | none => base := some a.appArg!
      | some b => unless b == a.appArg! do return none
    else changed := changed.push (f,a)
  let some b := base | return none
  let mut r ← go Γ b none
  for (f,a) in changed do
    let n := Name.str (copyName f) "set"
    unless env.contains n do throwError "no update of {f}"
    r ← via n (r.all ++ (← go Γ a none).all)
  return some r

def project (go : Go) (Γ : Ctx) (D : Name) (np i : Nat) (x : Expr) : M Tr := do
  let t ← go Γ x none
  if let .fvar id := t.c then
    if let some k := (← get).index[id]? then
      let v ← getVar k
      if v.t.c == t.c && v.str.isSome then
        return (← getVar (← openVar k)[i]!).t
  if let some (_,ys) ← isRelCtor D t.p then
    return (triplesFrom ys (3 * np))[i]!
  throwError "projection {D} {i} of {t.s}"

def step (go : Go) (Γ : Ctx) (e : Expr) (want : Option Expr) : M Tr := do
  match e with
  | .bvar i => return Γ.var i
  | .mdata _ e => go Γ e want
  | .lit (.natVal _) => return ⟨e,e,reflOf (.const ``Nat []) e⟩
  | .lam n t b _ =>
    let want := match want with
      | some (.forallE _ _ b _) => if b.hasLooseBVars then none else some b
      | _ => none
    let k ← fresh n (← ty (Γ.src t)) want.isSome
    let v ← getVar k
    let r ← body go (Γ.push v.t) b want
    let r ← close k r want
    return bindVars #[v] r
  | .letE n t v b _ =>
    let t := Γ.src t
    let x ← go Γ v (some t)
    if isAtom x.c then return ← go (Γ.push x) b want
    let k ← fresh n (← ty t) want.isSome
    let v ← getVar k
    let r ← body go (Γ.push v.t) b want
    let r ← close k r want
    let f := bindVars #[v] r
    return ⟨.letE n v.cty x.c f.c.bindingBody! false,.letE n t x.s f.s.bindingBody! false,mkAppN f.p x.all⟩
  | .proj D i x => project go Γ D (← getConstInfoInduct D).numParams i x
  | _ =>
  let f := e.getAppFn
  let args := e.getAppArgs
  match f with
  | .bvar i => return applyTr (Γ.var i) (← args.mapM fun a => go Γ a none)
  | .lam .. => go Γ e.headBeta want
  | .const n ls =>
    let env ← getEnv
    match n with
    | ``Aeneas.Std.bind =>
      let #[α,β,m,k] := args | throwError "bind"
      let A ← ty (Γ.src α); let B ← ty (Γ.src β)
      let res := Expr.app (.const ``Aeneas.Std.Result [.zero])
      let m ← go Γ m (some (res A.s))
      let k ← go Γ k (some (.forallE `a A.s (res B.s) .default))
      let c := match m.c with
        | .app (.app (.const ``Option.some _) _) v => (Expr.app k.c v)
        | _ => mkAppN (.const ``Option.rec [.succ .zero,.zero])
                #[A.c,konst (optionOf A.c) (optionOf B.c),noneOf B.c,k.c,m.c]
      return ⟨c,mkAppN f #[A.s,B.s,m.s,k.s],
        mkAppN (.const ``runs_bind []) (#[A.c,A.s,B.c,B.s,A.r,B.r] ++ m.all ++ k.all)⟩
    | ``Aeneas.Std.uncurry =>
      if args.size > 4 then
        let f ← go Γ (mkAppN f (args.extract 0 4)) none
        return applyTr f (← (args.extract 4 args.size).mapM fun a => go Γ a none)
      let #[α,β,γ,k] := args | throwError "uncurry"
      let A ← ty (Γ.src α); let B ← ty (Γ.src β); let C ← ty (Γ.src γ)
      let k ← go Γ k (some (.forallE `a A.s (.forallE `b B.s C.s .default) .default))
      let P := mkApp2 (.const ``Prod [.zero,.zero]) A.c B.c
      let c := Expr.lam `p P (mkAppN (.const ``Prod.rec [.succ .zero,.zero,.zero])
        #[A.c,B.c,konst P C.c,k.c,.bvar 0]) .default
      return ⟨c,mkAppN f #[A.s,B.s,C.s,k.s],
        mkAppN (.const ``maps_uncurry []) (#[A.c,A.s,B.c,B.s,C.c,C.s,A.r,B.r,C.r] ++ k.all)⟩
    | ``Aeneas.Std.Result.ok | ``Aeneas.Std.lift =>
      -- the largest number depends on the platform; the copy claims nothing about it
      if args.size == 2 && args[1]!.isConstOf ``Aeneas.Std.core.num.Usize.MAX then
        let A ← ty (Γ.src args[0]!)
        return ⟨noneOf A.c,Γ.src e,mkAppN (.const ``runs_none []) #[A.c,A.s,A.r,Γ.src e]⟩
      let #[α,a] := args | throwError "ok"
      let A ← ty (Γ.src α)
      if let .const m _ := a.getAppFn then
        if let some (thm,l) := liftPrim m a.getAppArgs then
          let r ← via thm (← select go Γ a.getAppArgs l)
          return { r with s := mkApp2 f A.s r.s.appArg! }
      let a ← go Γ a (some A.s)
      return ⟨someOf A.c a.c,mkApp2 f A.s a.s,mkAppN (.const ``runs_ok []) (#[A.c,A.s,A.r] ++ a.all)⟩
    | ``Aeneas.Std.Result.fail =>
      let A ← ty (Γ.src args[0]!)
      return ⟨noneOf A.c,Γ.src e,mkAppN (.const ``runs_none []) #[A.c,A.s,A.r,Γ.src e]⟩
    | ``ite =>
      let #[α,c,i,a,b] := args | throwError "extra arguments of if"
      if c.isAppOfArity ``GT.gt 4 && c.appArg!.isConstOf ``katlang_kernel.lexer.MAX_NOTICES then
        let x ← go Γ c.appFn!.appArg! none
        return ← via ``step_least (x.all.push (← normN go Γ 100 i))
      let T := (want.getD (Γ.src α))
      let τ ← ty T
      let c ← cond go Γ c
      let i ← normN go Γ 100 i
      let a ← body go Γ a (some T); let b ← body go Γ b (some T)
      return ⟨mkAppN (.const ``Bool.rec [.succ .zero]) #[konst (.const ``Bool []) τ.c,b.c,a.c,c.c],
        mkAppN f #[τ.s,c.s,i,a.s,b.s],
        mkAppN (.const ``step_ite []) (#[τ.c,τ.s,τ.r,c.c,c.s,i,c.p] ++ a.all ++ b.all)⟩
    | ``dite =>
      let #[α,c,i,a,b] := args | throwError "extra arguments of dite"
      let T := (want.getD (Γ.src α))
      let τ ← ty T
      -- `a` is `Eq.ndrec_symm y motive value x`
      unless headIs a ``Eq.ndrec_symm do throwError "dite"
      let c ← cond go Γ c
      let i ← normN go Γ 100 i
      let a ← body go Γ a.getAppArgs[3]! (some T)
      let .lam _ _ b _ := b | throwError "dite"
      if b.hasLooseBVar 0 then throwError "dite"
      let b ← body go Γ (b.lowerLooseBVars 1 1) (some T)
      let #[δ,x,y] := c.s.getAppArgs | throwError "dite"
      let yes := Expr.lam `e c.s (mkAppN (← const0 ``Eq.ndrec_symm)
        #[δ,y,konst δ τ.s,a.s,x,.bvar 0]) .default
      discard <| pure yes
      return ⟨mkAppN (.const ``Bool.rec [.succ .zero]) #[konst (.const ``Bool []) τ.c,b.c,a.c,c.c],
        (← via ``step_literal (#[τ.c,τ.s,τ.r,δ,x,y,c.c,i,c.p] ++ a.all ++ b.all)).s,
        mkAppN (.const ``step_literal []) (#[τ.c,τ.s,τ.r,δ,x,y,c.c,i,c.p] ++ a.all ++ b.all)⟩
    | ``Decidable.decide =>
      let #[c,i] := args | throwError "decide"
      let c ← cond go Γ c
      let i ← normN go Γ 100 i
      via ``bool_decide #[c.c,c.s,i,c.p]
    | ``Aeneas.Std.massert =>
      let #[c,i] := args | throwError "massert"
      let c ← cond go Γ c
      let i ← normN go Γ 100 i
      via ``run_massert #[c.c,c.s,i,c.p]
    | ``bne =>
      let #[α,_,a,b] := args | throwError "bne"
      let α ← headType 20 (Γ.src α)
      if α.isConstOf ``Bool then
        return ← via ``bools_bne ((← go Γ a none).all ++ (← go Γ b none).all)
      unless headIs α ``Aeneas.Std.UScalar do throwError "bne on {α}"
      let r ← via ``bool_bne (#[α.appArg!] ++ (← go Γ a none).all ++ (← go Γ b none).all)
      return r
    | ``OfNat.ofNat =>
      let some k := e.nat? | throwError "number {e}"
      return ⟨mkRawNatLit k,e,reflOf (.const ``Nat []) (mkRawNatLit k)⟩
    | ``Aeneas.Std.Usize.ofNat | ``Aeneas.Std.U8.ofNat | ``Aeneas.Std.U16.ofNat |
      ``Aeneas.Std.U64.ofNat | ``Aeneas.Std.U128.ofNat =>
      let some k := args[0]!.nat? | throwError "number {e}"
      let thm := if n == ``Aeneas.Std.Usize.ofNat then ``lit_usize else if n == ``Aeneas.Std.U8.ofNat then ``lit_u8
        else if n == ``Aeneas.Std.U16.ofNat then ``lit_u16
        else if n == ``Aeneas.Std.U64.ofNat then ``lit_u64 else ``lit_u128
      return ⟨mkRawNatLit k,e,mkAppN (.const thm []) args⟩
    | ``Aeneas.Std.UScalar.mk =>
      -- only the bits of a matched number
      let #[t,b] := args | throwError "UScalar.mk"
      let .bvar i := b | throwError "UScalar.mk"
      let b := Γ.var i
      return ⟨b.c,mkApp2 f (Γ.src t) b.s,b.p⟩
    | ``Aeneas.Std.Discriminant.read_discriminant =>
      let .const inst _ := args[2]!.getAppFn | throwError "discriminant"
      let some (.defnInfo d) := env.find? inst | throwError "discriminant"
      let v := d.value.beta args[2]!.getAppArgs
      go Γ (Expr.app v.appArg! args[3]!).headBeta want
    | ``HShiftLeft.hShiftLeft =>
      let #[_,_,_,_,a,b] := args | throwError "shift"
      let .const ``Aeneas.Std.I32.ofInt _ := b.getAppFn | throwError "shift by {b}"
      let some k := b.getAppArgs[0]!.getAppArgs[1]?.bind Expr.rawNatLit? | throwError "shift by {b}"
      let k := mkRawNatLit k
      let eq := reflOf (.const ``Int []) (.app (.const ``Int.ofNat []) k)
      via ``u128_shift ((← go Γ a none).all ++ #[k,b,eq])
    | ``HOr.hOr =>
      let #[_,_,_,_,a,b] := args | throwError "or"
      via ``u128_or ((← go Γ a none).all ++ (← go Γ b none).all)
    | ``HDiv.hDiv | ``HMod.hMod | ``HAdd.hAdd | ``HSub.hSub =>
      let #[α,_,_,i,a,b] := args | throwError "arithmetic"
      let α ← headType 20 (Γ.src α)
      unless headIs α ``Aeneas.Std.UScalar && i.getAppFn.constName?.any (`Aeneas.Std).isPrefixOf do
        throwError "arithmetic on {α}"
      let t := α.appArg!
      let xs := (← go Γ a none).all ++ (← go Γ b none).all
      if n == ``HDiv.hDiv then via ``scalar_div (#[t] ++ xs)
      else if n == ``HMod.hMod then via ``scalar_rem (#[t] ++ xs)
      else
        unless t.isConstOf ``Aeneas.Std.UScalarTy.Usize do throwError "arithmetic on {t}"
        via (if n == ``HAdd.hAdd then ``usize_plus else ``usize_minus) xs
    | _ =>
    if n == (← get).self then
      if let some ih := (← get).loop then
        let ts ← argTriples go Γ (← getConstInfo n).type args
        let r := applyTr ih ts
        let some w := want | throwError "recursion without a type"
        let τ ← ty w
        return { r with c := mkApp2 (.const ``tail []) τ.c r.c }
    if args.any (·.isConstOf ``Aeneas.Std.core.num.Usize.MAX) then
      let m := Name.str (copyName n) "max"
      if env.contains m then
        let xs ← (args.filter fun a => !a.isConstOf ``Aeneas.Std.core.num.Usize.MAX).mapM fun a => go Γ a none
        return ← via m (flat xs)
    if env.contains (sameName n) && !(env.find? n matches some (.inductInfo _)) then
      let ci ← getConstInfo n
      let ts ← argTriples go Γ (ci.type.instantiateLevelParams ci.levelParams ls) args
      if env.contains (copyName n) then
        return applyTr ⟨.const (copyName n) [],f,.const (sameName n) []⟩ ts
      return ← via (sameName n) (flat ts)
    if let some (thm,l) := prim n args then return ← via thm (← select go Γ args l)
    if let some (thm,l) := liftPrim n args then
      discard <| pure (thm,l)
      throwError "stopping step {n} inside a value"
    if let some (.ctorInfo c) := env.find? n then
      if let some r ← update go Γ c args then return r
      return ← ctorApp go Γ c e args
    if let .str D "casesOn" := n then
      if let some (.inductInfo i) := env.find? D then return ← matchOn go Γ D i args want
    if let some info := env.getProjectionFnInfo? n then
      if args.size > info.numParams then
        let r ← project go Γ info.ctorName.getPrefix info.numParams info.i args[info.numParams]!
        return applyTr r (← (args.extract (info.numParams + 1) args.size).mapM fun a => go Γ a none)
    match env.find? n with
    | some (.defnInfo d) =>
      if isSource env n && !(isMatcherCore env n) then throwError "missing {n}"
      go Γ ((d.value.instantiateLevelParams d.levelParams ls).beta args) want
    | _ => throwError "unsupported {n}"
  | _ => throwError "unsupported term {e}"

/-- The first field of this statement whose copy can be stuck. -/
def findPart (env : Environment) : Expr → Option Expr
  | .app f a =>
    if f.isConst && env.contains (.str (copyName f.constName!) "part") then some (.app f a)
    else (findPart env f).orElse fun _ => findPart env a
  | .mdata _ b => findPart env b
  | .letE _ _ v _ _ => findPart env v
  | _ => none

/-- Replace a term by a new outermost bound variable. -/
def swapPart (t : Expr) : Nat → Expr → Expr := fun d e =>
  if e == t.liftLooseBVars 0 d then .bvar d else
  match e with
  | .app f a => .app (swapPart t d f) (swapPart t d a)
  | .lam n a b i => .lam n (swapPart t d a) (swapPart t (.succ d) b) i
  | .forallE n a b i => .forallE n (swapPart t d a) (swapPart t (.succ d) b) i
  | .letE n a v b x => .letE n (swapPart t d a) (swapPart t d v) (swapPart t (.succ d) b) x
  | .mdata m b => .mdata m (swapPart t d b)
  | .proj s i b => .proj s i (swapPart t d b)
  | .bvar i => if i < d then .bvar i else .bvar (.succ i)
  | e => e

/-- Read such a field before the statement. -/
def hoist (go : Go) (Γ : Ctx) (e want f : Expr) : M Tr := do
  let x ← go Γ f.appArg! none
  let thm := Name.str (copyName f.appFn!.constName!) "part"
  let mut t := (← getConstInfo thm).type
  for _ in x.all do
    let .forallE _ _ b _ := t | throwError "arity of {thm}"
    t := b
  let #[_,α,_,m,s] := (t.instantiateRev x.all).getAppArgs | throwError "conclusion of {thm}"
  let A ← ty α; let B ← ty want.appArg!
  let v ← getVar (← fresh `x A false)
  let r ← body go (Γ.push v.t) (swapPart f 0 e) (some want)
  let g := bindVars #[v] r
  return ⟨mkAppN (.const ``Option.rec [.succ .zero,.zero])
      #[A.c,konst (optionOf A.c) (optionOf B.c),noneOf B.c,g.c,m.headBeta],.app g.s s,
    mkAppN (.const ``runs_let []) (#[A.c,A.s,B.c,B.s,A.r,B.r,m,s,mkAppN (.const thm []) x.all] ++ g.all)⟩

def tr : Nat → Go
  | 0, _, _, _ => throwError "term too deep"
  | .succ n, Γ, e, want => do
    let some w := want | step (tr n) Γ e want
    unless w.isAppOf ``Aeneas.Std.Result do return ← step (tr n) Γ e want
    try step (tr n) Γ e want
    catch ex =>
      if let some f := findPart (← getEnv) e then return ← hoist (tr n) Γ e w f
      let A ← ty w.appArg!
      let s := Γ.src e
      let m ← ex.toMessageData.toString
      modify fun s => { s with holes := s.holes.push (s.self,(m.take 300).toString) }
      return ⟨noneOf A.c,s,mkAppN (.const ``runs_none []) #[A.c,A.s,A.r,s]⟩

/-! ### Functions -/

def fuel : Expr := mkRawNatLit 1000000

/-- Parameters of a function, with its body and its result type. -/
def function (f : Name) : M Unit := do
  modify fun s => { s with vars := #[], index := {}, opened := {}, parts := 0, self := f, loop := none }
  let ci ← getConstInfo f
  let zero := ci.levelParams.map fun _ => Level.zero
  let env ← getEnv
  let mut t := ci.type.instantiateLevelParams ci.levelParams zero
  let isLoop := (Lean.Elab.PartialFixpoint.eqnInfoExt.find? env f).isSome
  let mut Γ : Ctx := {}
  let mut ks : Array Nat := #[]
  let fc := Expr.const f zero
  let param (n : Name) (d : Expr) : M Nat := do
    if d.isSort then freshSort n else fresh n (← ty d) true
  let cn := copyName f
  if isLoop then
    let some eq ← getUnfoldEqnFor? f (nonRec := true) | throwError "no equation for {f}"
    let ei ← getConstInfo eq
    let mut q := ei.type.instantiateLevelParams ei.levelParams (ei.levelParams.map fun _ => .zero)
    -- the function itself comes first; its type is known after the parameters
    let n := (← get).count
    let ih : Tr := ⟨freshId n "c",fc,freshId n "p"⟩
    let k0 ← addVar { nm := `ih, t := ih, cty := default, sty := default, pty := default, sort := false, str := none }
    while q.isForall do
      let .forallE m d b _ := q | break
      let k ← param m (Γ.src d)
      ks := ks.push k
      Γ := Γ.push (← getVar k).t
      q := b
      let .forallE _ _ b _ := t | throwError "type of {f}"
      t := b
    let vs ← ks.mapM getVar
    let want := t.instantiateRev Γ.ss
    let τ ← ty want
    let cs := vs.flatMap Var.cs; let ps := vs.flatMap Var.ps
    let T := pis cs τ.c
    let call := mkAppN fc (vs.map (·.t.s))
    let ihv : Var := { nm := `ih, t := ih, cty := T, sty := default,
                       pty := pis ps (mkApp2 τ.r (mkAppN ih.c (vs.map (·.t.c))) call), sort := false, str := none }
    modify fun s => { s with vars := s.vars.set! k0 ihv, loop := some ih }
    let mut r ← tr 100000 Γ q.appArg! (some want)
    for k in ks.reverse do r ← close k r (some want)
    let sn := Name.str cn "step"; let gn := Name.str cn "go"
    let A := τ.r.getAppArgs
    addDef sn (.forallE `ih T T .default) (lams (#[(ih.c,T)] ++ cs) r.c)
    let e := mkAppN (.const eq (ei.levelParams.map fun _ => .zero)) (vs.map (·.t.s))
    addThm (.str sn "same")
      (pis (ihv.ps ++ ps) (mkApp2 τ.r (mkAppN (.app (.const sn []) ih.c) (vs.map (·.t.c))) call))
      (lams (ihv.ps ++ ps) (mkAppN (.const ``step_fix []) #[τ.c,τ.s,r.c,call,r.s,τ.r,e,r.p]))
    let nat := Expr.const ``Nat []
    let level : Level := if vs.any (·.sort) then .succ (.succ .zero) else .succ .zero
    addDef gn (.forallE `n nat T .default) (.lam `n nat (mkAppN (.const ``Nat.rec [level])
      #[konst nat T,lams cs (noneOf A[0]!),.lam `n nat (.lam `ih T (.app (.const sn []) (.bvar 0)) .default) .default,
        .bvar 0]) .default)
    let goal (n : Expr) := pis ps (mkApp2 τ.r (mkAppN (.app (.const gn []) n) (vs.map (·.t.c))) call)
    let x := freshId n "n"; let y := freshId n "i"
    addThm (.str gn "same") (pis #[(x,nat)] (goal x)) (lams #[(x,nat)] (mkAppN (.const ``Nat.rec [.zero])
      #[lams #[(x,nat)] (goal x),lams ps (mkAppN (.const ``runs_none []) (A ++ #[call])),
        lams #[(x,nat),(y,goal x)] (mkApp2 (.const (.str sn "same") []) (.app (.const gn []) x) y),x]))
    addDef cn T (.app (.const gn []) fuel)
    addThm (sameName f) (pis ps (mkApp2 τ.r (mkAppN (.const cn []) (vs.map (·.t.c))) call))
      (.app (.const (.str gn "same") []) fuel)
  else
    let some (.defnInfo d) := env.find? f | throwError "no definition {f}"
    let mut q := d.value.instantiateLevelParams d.levelParams zero
    while q.isLambda do
      let .lam m a b _ := q | break
      let k ← param m (Γ.src a)
      ks := ks.push k
      Γ := Γ.push (← getVar k).t
      q := b
      let .forallE _ _ b _ := t | throwError "type of {f}"
      t := b
    let vs ← ks.mapM getVar
    let want := t.instantiateRev Γ.ss
    let τ ← ty want
    let mut r ← tr 100000 Γ q (some want)
    for k in ks.reverse do r ← close k r (some want)
    let cs := vs.flatMap Var.cs; let ps := vs.flatMap Var.ps
    addDef cn (pis cs τ.c) (lams cs r.c)
    addThm (sameName f)
      (pis ps (mkApp2 τ.r (mkAppN (.const cn []) (vs.map (·.t.c))) (mkAppN fc (vs.map (·.t.s)))))
      (lams ps r.p)
  modify fun s => { s with written := s.written + 1 + s.parts }

/-! ### All functions below a root -/

def used (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some c := env.find? n | return #[]
  match c with
  | .defnInfo d =>
    if (Lean.Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then
      let some eq ← getUnfoldEqnFor? n (nonRec := true) | return #[]
      return (← getConstInfo eq).type.getUsedConstants
    return d.value.getUsedConstants
  | _ => return #[]

/-- Source functions reached from the roots, users last. -/
def order (roots : List Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo : List (Name × Bool) := roots.map (·,false)
  while !todo.isEmpty do
    let (n,done) := todo.head!
    todo := todo.tail!
    if done then out := out.push n; continue
    if seen.contains n then continue
    seen := seen.insert n
    if env.contains (sameName n) then continue
    let isFun := env.find? n matches some (.defnInfo _) && (env.getProjectionFnInfo? n).isNone
    unless isFun do continue
    todo := (n,true) :: todo
    for u in ← used n do
      if isSource env u && !seen.contains u then todo := (u,false) :: todo
  return out

def writeAll (roots : List Name) : M Unit := do
  for f in ← order roots do
    let env ← getEnv
    if isMatcherCore env f || env.contains (sameName f) || isAuxRecursor env f then continue
    let some c := env.find? f | continue
    if c.type.getForallBody.isAppOf ``Aeneas.Std.Discriminant then continue
    if c.type.getForallBody.isSort then continue
    try withCurrHeartbeats (function f)
    catch ex =>
      let m ← ex.toMessageData.toString
      modify fun s => { s with holes := s.holes.push (f,"FUNCTION " ++ (m.take 600).toString) }

end Write

/-- `copy_runs f g` writes the copies of these functions and of all functions they use.
A number in front tells how many statements stay without a copy. -/
elab "copy_runs " k:(num)? ns:ident+ : command => liftTermElabM do
  let roots ← ns.toList.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let ((),s) ← (Write.writeAll roots).run {}
  let mut m := m!"written {s.written}, left out {s.holes.size}"
  for (f,h) in s.holes do m := m ++ m!"\n{f}: {h}"
  trace[Meta.debug] m
  unless s.holes.size == (k.map (·.getNat)).getD 0 do throwError m

/-- `copy_types T, U` writes the copies of these types only. -/
elab "copy_types " ts:term,+ : command => liftTermElabM do
  for t in ts.getElems do
    let t ← instantiateMVars (← Term.elabType t)
    let _ ← (Write.ty t).run {}

/-- `copy_given f k := t` names a written theorem as step `k` for the copy of `f`. -/
elab "copy_given " f:ident k:ident " := " t:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let t ← realizeGlobalConstNoOverloadWithInfo t
  let c ← getConstInfo t
  addDecl (.thmDecl { «name» := .str (Write.copyName f) k.getId.toString, levelParams := [],
                      type := c.type, value := .const t [] })

end RustM4.SourceRuns
