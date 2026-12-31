import Proofs.M4.SourceRunsNames
import Proofs.M4.RootSupply
import Proofs.M4.Prefix

/-! Two complete runs whose graph is read back as a canonical tree: a denied member read
and a root whose second row lacks its input. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

section

variable {α : Type}

def three (v : alloc.vec.Vec α) : Result (α × α × α) := do
  massert (alloc.vec.Vec.len v = 3#usize)
  let x ← nth v 0#usize
  let y ← nth v 1#usize
  let z ← nth v 2#usize
  ok (x,y,z)

private theorem three_ok {v : alloc.vec.Vec α} {r : α × α × α} (h : three v = ok r) :
    v.val = [r.1,r.2.1,r.2.2] := by
  simp only [three,bind_iff,massert_iff,nth_iff,ok_iff] at h
  obtain ⟨_,h0,x,h1,y,h2,z,h3,rfl⟩ := h
  have len : v.val.length = 3 := by simpa using congrArg UScalar.val h0
  generalize v.val = l at *
  match l, len with
  | [a,b,c], _ =>
    cases Option.some.inj h1
    cases Option.some.inj h2
    cases Option.some.inj h3
    rfl

end

/-! ### Parts of a tree -/

def signed (d : graph.Definition) : Result Unit :=
  match d with
  | .Written => ok ()
  | .Inferred => ok ()
  | _ => fail .panic

private theorem signed_ok {d : graph.Definition} {u : Unit} (h : signed d = ok u) :
    ∃ w, HostRules.signed d = some w := by
  unfold signed at h
  split at h
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact absurd h fail_not_ok

/-- An ordinary body without opens: what it stores, its patterns and its rows. -/
def frame (g : graph.Graph) (i : graph.Instance) :
    Result (graph.Algorithm × alloc.vec.Vec graph.Pattern × alloc.vec.Vec graph.Node) := do
  let a ← nth g.bodies i
  absent a.module
  massert (a.pending = false)
  absent a.parent
  signed a.kind
  let ps ← nth g.patterns a.parameters
  let os ← nth g.rows a.opens
  empty os
  let rs ← nth g.rows a.output
  ok (a,ps,rs)

private theorem frame_view {g : graph.Graph} {i : graph.Instance}
    {r : graph.Algorithm × alloc.vec.Vec graph.Pattern × alloc.vec.Vec graph.Node} (h : frame g i = ok r)
    {acc : List host.Access} {word : graph.Name → String} {qs : List KatLang.ParameterPattern}
    {ds : List KatLang.PropDef} {es : List KatLang.Expr} (params : HostTree.Parameters g word r.2.1.val qs)
    (members : HostTree.View g acc word (.members r.1.properties.val) (.members ds))
    (rows : HostTree.View g acc word (.rows r.2.2.val) (.rows es)) :
    HostTree.View g acc word (.body i) (.body (.mk none qs [] ds es (HostTree.stamp r.1))) := by
  simp only [frame,bind_iff,massert_iff,nth_iff,absent_iff,empty_iff,ok_iff] at h
  obtain ⟨a,h1,_,h2,_,h3,_,h4,_,h5,ps,h6,os,h7,_,h8,rs,h9,rfl⟩ := h
  obtain ⟨w,hw⟩ := signed_ok h5
  have none' : HostTree.View g acc word (.parent a.parent) (.parent none) := by rw [h4]; exact .root
  have opens : HostTree.View g acc word (.bundle a.opens) (.rows []) := .bundle h7 (by rw [h8]; exact .nil)
  exact .ordinary ⟨h1,h2,h3⟩ hw h6 params opens members (.bundle h9 rows) none'

/-- The one ordinary parameter in a pattern list. -/
def binder (g : graph.Graph) (ps : alloc.vec.Vec graph.Pattern) (t : Slice U16) : Result graph.Name := do
  let p ← lone ps
  let c ← captured p.kind
  normal c.mode
  massert (c.hole = false)
  spells g c.name t
  ok c.name

private theorem binder_view {g : graph.Graph} {ps : alloc.vec.Vec graph.Pattern} {t : Slice U16}
    {x : graph.Name}
    (h : binder g ps t = ok x) {s : String} (k : t.val = RustM2.Encoding.units s)
    {word : graph.Name → String} (w : word x = s) :
    HostTree.Worded g word x ∧ HostTree.Parameters g word ps.val [.capture ⟨word x,.normal⟩] := by
  simp only [binder,bind_iff,massert_iff,lone_iff,ok_iff] at h
  obtain ⟨p,h1,c,h2,_,h3,_,h4,_,h5,rfl⟩ := h
  have worded : HostTree.Worded g word c.name := by
    unfold HostTree.Worded; rw [w]; exact spelled_ok h5 k
  refine ⟨worded,?_⟩
  have := HostTree.Parameters.capture (captured_ok h2) h4 worded (.nil (g := g) (word := word))
  rw [normal_ok h3] at this
  rw [h1]; exact this

private theorem binder_word {g : graph.Graph} {ps : alloc.vec.Vec graph.Pattern} {t : Slice U16}
    {x : graph.Name}
    (h : binder g ps t = ok x) {s : String} (k : t.val = RustM2.Encoding.units s) : Required.word g x s := by
  simp only [binder,bind_iff,massert_iff,ok_iff] at h
  obtain ⟨p,h1,c,h2,_,h3,_,h4,_,h5,rfl⟩ := h
  exact spelled_ok h5 k

def numeral (g : graph.Graph) (n : graph.Node) (d : graph.Number) : Result Unit := do
  let t ← term g n
  match t with
  | .Number k => massert (k = d)
  | _ => fail .panic

private theorem numeral_view {g : graph.Graph} {n : graph.Node} {d : graph.Number} {u : Unit}
    (h : numeral g n d = ok u)
    {acc : List host.Access} {word : graph.Name → String} {i : Int} (v : Heads.Integer d i) :
    HostTree.View g acc word (.node n) (.expr (.num i)) := by
  simp only [numeral,bind_iff] at h
  obtain ⟨t,h1,h2⟩ := h
  obtain ⟨e,e1,e2⟩ := term_ok h1
  split at h2
  · rw [massert_iff] at h2
    subst h2
    exact .node e1 (by rw [e2]; exact .number v)
  · exact absurd h2 fail_not_ok

private theorem parameter_view {g : graph.Graph} {n : graph.Node} {t : graph.Term} {x : graph.Name}
    (h : term g n = ok t) (k : input t = ok x) {acc : List host.Access} {word : graph.Name → String}
    (w : HostTree.Worded g word x) : HostTree.View g acc word (.node n) (.expr (.param (word x))) := by
  obtain ⟨e,e1,e2⟩ := term_ok h
  exact .node e1 (by rw [e2,input_ok k]; exact .parameter w)

private theorem read_view {g : graph.Graph} {n : graph.Node} {t : graph.Term} {x : graph.Name}
    (h : term g n = ok t) (k : read t = ok x) {acc : List host.Access} {word : graph.Name → String}
    (w : HostTree.Worded g word x) : HostTree.View g acc word (.node n) (.expr (.resolve (word x))) := by
  obtain ⟨e,e1,e2⟩ := term_ok h
  exact .node e1 (by rw [e2,read_ok k]; exact .read w)

/-! ### A root whose second row lacks its input -/

def before (x : exposure.rows.Gate) (i : Usize) : Result Unit :=
  match x with
  | .Before j => massert (j = i)
  | _ => fail .panic

private theorem before_ok {x : exposure.rows.Gate} {i : Usize} {u : Unit} (h : before x i = ok u) :
    x = .Before i := by
  unfold before at h
  split at h
  · rw [massert_iff] at h; rw [h]
  · exact absurd h fail_not_ok

def inferred (d : graph.Definition) : Result Unit :=
  match d with
  | .Inferred => ok ()
  | _ => fail .panic

def rootRows (nx : Slice U16) (one zero : graph.Number) (a : Analysis) : Result graph.Name := do
  admitted a.admission
  let root ← given a.root
  let f ← frame a.program root
  inferred f.1.kind
  let x ← binder a.program f.2.1 nx
  empty f.1.properties
  let r ← three f.2.2
  numeral a.program r.1 one
  let t ← term a.program r.2.1
  let q ← input t
  massert (q = x)
  numeral a.program r.2.2 zero
  let e ← given a.exposure.rows
  let ns ← three e.names
  empty ns.1
  let m ← lone ns.2.1
  massert (m = x)
  empty ns.2.2
  massert (e.first = 1#usize)
  let gate ← exposure.rows.Exposure.gate a.exposure a.program root
  before gate 1#usize
  ok x

def rootRowsRun (nx : Slice U16) (one zero : graph.Number) (t : Slice U16) : Result Unit := do
  let d ← katlang_kernel.run t
  let _x ← rootRows nx one zero d.input
  ok ()

/-! ### A denied member read -/

/-- The one declaration of a body, with what it requires. -/
def declared (a : Analysis) (b : graph.Algorithm) (owner : graph.Instance) (t : Slice U16) :
    Result (graph.Member × graph.Property × alloc.vec.Vec exposure.Requirement) := do
  let k ← lone b.properties
  let p ← nth a.program.members k
  massert (p.owner = owner)
  spells a.program p.name t
  let r ← nth a.exposure.members k
  ok (k,p,r)

private theorem declared_ok {a : Analysis} {b : graph.Algorithm} {owner : graph.Instance} {t : Slice U16}
    {r : graph.Member × graph.Property × alloc.vec.Vec exposure.Requirement} (h : declared a b owner t = ok r)
    {s : String} (k : t.val = RustM2.Encoding.units s) :
    b.properties.val = [r.1] ∧ a.program.members.val[r.1.val]? = some r.2.1 ∧ r.2.1.owner = owner ∧
      Required.word a.program r.2.1.name s ∧ a.exposure.members.val[r.1.val]? = some r.2.2 := by
  simp only [declared,bind_iff,massert_iff,nth_iff,lone_iff,ok_iff] at h
  obtain ⟨m,h1,p,h2,_,h3,_,h4,q,h5,rfl⟩ := h
  exact ⟨h1,h2,h3,spelled_ok h4 k,h5⟩

/-- `P`: its body adds one to the owner's parameter. -/
def inside (g : graph.Graph) (i : graph.Instance) (x : graph.Name) (one : graph.Number) :
    Result graph.Algorithm := do
  let f ← frame g i
  empty f.2.1
  empty f.1.properties
  let n ← lone f.2.2
  let t ← term g n
  let e ← plus t
  let l ← term g e.1
  let q ← input l
  massert (q = x)
  numeral g e.2 one
  ok f.1

private theorem inside_view {g : graph.Graph} {i : graph.Instance} {x : graph.Name} {one : graph.Number}
    {b : graph.Algorithm} (h : inside g i x one = ok b) {acc : List host.Access} {word : graph.Name → String}
    (w : HostTree.Worded g word x) (v : Heads.Integer one 1) :
    HostTree.View g acc word (.body i)
      (.body (.mk none [] [] [] [.binary .add (.param (word x)) (.num 1)] (HostTree.stamp b))) := by
  simp only [inside,bind_iff,massert_iff,lone_iff,empty_iff,ok_iff] at h
  obtain ⟨f,h1,_,h2,_,h3,n,h4,t,h5,e,h6,l,h7,q,h8,_,rfl,_,h9,rfl⟩ := h
  obtain ⟨y,y1,y2⟩ := term_ok h5
  refine frame_view h1 (by rw [h2]; exact .nil) (by rw [h3]; exact .members_nil) ?_
  rw [h4]
  refine .cons (.node y1 ?_) .nil
  rw [y2,plus_ok h6]
  exact .binary .add (parameter_view h7 h8 w) (numeral_view h9 v)

/-- `G.P`: the dot edge with its written receiver and its extension read. -/
def path (g : graph.Graph) (n : graph.Node) (gn pn : graph.Name) : Result Unit := do
  let t ← term g n
  let d ← dotted t
  massert (d.2.1 = pn)
  let r ← term g d.1
  let x ← read r
  massert (x = gn)
  let s ← term g d.2.2.2
  let y ← read s
  massert (y = pn)

private theorem path_view {g : graph.Graph} {n : graph.Node} {gn pn : graph.Name} {u : Unit}
    (h : path g n gn pn = ok u)
    {acc : List host.Access} {word : graph.Name → String} (hg : HostTree.Worded g word gn)
    (hp : HostTree.Worded g word pn) : HostTree.View g acc word (.node n)
      (.expr (.dotMember (.resolve (word gn)) (word pn) (.resolve (word pn)) none)) := by
  simp only [path,bind_iff,massert_iff] at h
  obtain ⟨t,h1,d,h2,_,rfl,r,h3,x,h4,_,rfl,s,h5,y,h6,h7⟩ := h
  obtain ⟨e,e1,e2⟩ := term_ok h1
  refine .node e1 ?_
  rw [e2,dotted_ok h2]
  exact .dot hp (read_view h3 h4 hg) (by rw [← h7] at hp ⊢; exact read_view h5 h6 hp) .absent

def deniedGraph (ng np nx : Slice U16) (one zero : graph.Number) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  let root ← given a.root
  let f ← frame a.program root
  empty f.2.1
  let dg ← declared a f.1 root ng
  massert (dg.2.1.public = false)
  empty dg.2.2
  let n ← lone f.2.2
  let o ← frame a.program dg.2.1.body
  let x ← binder a.program o.2.1 nx
  let dp ← declared a o.1 dg.2.1.body np
  massert (dp.2.1.public = true)
  let q ← lone dp.2.2
  massert (q.name = x)
  massert (q.owner = dg.2.1.body)
  massert (q.depth = 0#usize)
  let _b ← inside a.program dp.2.1.body x one
  let z ← lone o.2.2
  numeral a.program z zero
  path a.program n dg.2.1.name dp.2.1.name
  massert (¬ dg.2.1.name = dp.2.1.name)
  massert (¬ dg.2.1.name = x)
  massert (¬ dp.2.1.name = x)
  deniedAt n np a es ls

/-- The input of a run that executed nothing. -/
def silent (t : Slice U16) : Result Analysis := do
  let d ← katlang_kernel.run t
  absent d.execution
  ok d.input

end Look

/-! ## The canonical trees -/

/-- `1`, `x` and `0` in a root with the input `x`. -/
def missingTree (i : Nat) : KatLang.Algorithm :=
  .mk none [.capture ⟨"x",.normal⟩] [] [] [.num 1,.param "x",.num 0] (some (.shared i))

/-- The canonical program of the denied read. The numbers are identities. -/
def deniedTree (r g p mg mp : Nat) : KatLang.Algorithm :=
  let inner : KatLang.PropDef :=
    { «name» := "P", alg := .mk none [] [] [] [.binary .add (.param "x") (.num 1)] (some (.shared p)),
      isPublic := true, exposure := .localCapturedAncestorParams ["x"], identity := some (.shared mp),
      requiredOwnerDepths := some [("x",some 0)] }
  let outer : KatLang.PropDef :=
    { «name» := "G", alg := .mk none [.capture ⟨"x",.normal⟩] [] [inner] [.num 0] (some (.shared g)),
      isPublic := false, exposure := .exported, identity := some (.shared mg), requiredOwnerDepths := none }
  .mk none [] [] [outer] [.dotMember (.resolve "G") "P" (.resolve "P") none] (some (.shared r))

private theorem denied_exposures (r g p mg mp : Nat) :
    KatLang.derivedExposures (.algorithmExpr (deniedTree r g p mg mp)) =
      some (KatLang.memberExposures (.algorithmExpr (deniedTree r g p mg mp))) := by by_running

private theorem denied_reads (r g p mg mp : Nat) :
    (KatLang.neverPassingReads (.algorithmExpr (deniedTree r g p mg mp))).map (·.map (·.member)) =
      some ["P"] := by by_running

theorem denied_judged (r g p mg mp : Nat) : ∃ classified rounds,
    KatLang.deriveExposure (.algorithmExpr (deniedTree r g p mg mp)) = .complete classified rounds ∧
      KatLang.memberExposures classified = KatLang.memberExposures (.algorithmExpr (deniedTree r g p mg mp)) ∧
      (KatLang.neverPassingReads (.algorithmExpr (deniedTree r g p mg mp))).map (·.map (·.member)) =
        some ["P"] := by
  have h := denied_exposures r g p mg mp
  unfold KatLang.derivedExposures at h
  split at h
  · rename_i c n e
    exact ⟨c,n,e,Option.some.inj h,denied_reads r g p mg mp⟩
  · cases h

/-! ## Numbers and permissions -/

/-- The stored literal of a small natural number. -/
def digit (c : Nat) (small : c < 10^34) : graph.Number :=
  (UScalar.ofNatCore (6176 * 2^113 + c) (by
    have : UScalarTy.U128.numBits = 128 := rfl
    rw [this]; omega) : U128)

theorem digit_integer (c : Nat) (small : c < 10^34) : Heads.Integer (digit c small) c := by
  refine ⟨false,c,6176,c,⟨small,by decide⟩,?_,rfl,by simp⟩
  change 6176 * 2^113 + c = (if false then 2^127 else 0) + 6176 * 2^113 + c
  simp

private theorem exported_property (word : graph.Name → String) (m : graph.Member) (p : graph.Property)
    {r : alloc.vec.Vec exposure.Requirement} (h : r.val = []) (a : KatLang.Algorithm) :
    HostTree.property word m p (some (Rows.permissions r)) a =
      { «name» := word p.name, alg := a, isPublic := p.public, exposure := .exported,
        identity := some (.shared m.val), requiredOwnerDepths := none } ∧
    ∀ g, HostTree.Known g word (some (Rows.permissions r)) := by
  have e : Rows.permissions r = .Exported := by simp [Rows.permissions,h]
  rw [e]; exact ⟨rfl,fun _ => trivial⟩

private theorem captured_property (word : graph.Name → String) (m : graph.Member) (p : graph.Property)
    {r : alloc.vec.Vec exposure.Requirement} {q : exposure.Requirement} (h : r.val = [q])
    (a : KatLang.Algorithm) :
    HostTree.property word m p (some (Rows.permissions r)) a =
      { «name» := word p.name, alg := a, isPublic := p.public,
        exposure := .localCapturedAncestorParams [word q.name], identity := some (.shared m.val),
        requiredOwnerDepths := some [(word q.name,some q.depth.val)] } ∧
    ∀ g, HostTree.Worded g word q.name → HostTree.Known g word (some (Rows.permissions r)) := by
  have e : r.val.isEmpty = false := by rw [h]; rfl
  constructor
  · simp [Rows.permissions,HostTree.property,HostTree.exposure,HostTree.depths,alloc.vec.Vec.from_val,h]
  · intro g w
    simp only [Rows.permissions,HostTree.Known,h]
    refine ⟨by simpa using w,?_⟩
    intro v e'
    cases Option.some.inj e'
    simpa [alloc.vec.Vec.from_val] using w

/-! ## The checks give the clauses -/

private theorem observed {e : exposure.Exposure} {r : exposure.rows.RowInputs} (saved : e.rows = some r)
    (first : r.first = 1#usize) {spell : graph.Name → KatLang.Ident}
    (names : Rows.written r spell = [[],["x"],[]]) (i : Nat) :
    Rows.Observation e spell (missingTree i) (.Before 1#usize) := by
  intro ctx
  have out : (KatLang.wireToCaller ctx (missingTree i)).output = [.num 1,.param "x",.num 0] := by
    unfold KatLang.wireToCaller missingTree; split <;> exact rfl
  have answer : (KatLang.wireToCaller ctx (missingTree i)).acceptsZeroSuppliedArguments = false := by
    unfold KatLang.wireToCaller missingTree; split <;> exact rfl
  have gate : KatLang.rootRowGate? (KatLang.wireToCaller ctx (missingTree i)) (Rows.written r spell) =
      some ([.num 1],["x"]) := by
    rw [names]; unfold KatLang.rootRowGate?; rw [out]; rfl
  exact ⟨answer,r,["x"],saved,first,by simp,gate,fun α run state => Rows.previous α run _ state gate⟩

theorem rootRows_ok {nx : Slice U16} {one zero : graph.Number} {a : Analysis} {x : graph.Name}
    (h : Look.rootRows nx one zero a = ok x) (k : nx.val = RustM2.Encoding.units "x")
    (v1 : Heads.Integer one 1) (v0 : Heads.Integer zero 0) : ∃ id i r,
      a.admission = some .Admitted ∧ a.root = some id ∧
      Rows.Decodes a.exposure a.program id (fun _ => "x") (missingTree i) ∧ a.exposure.rows = some r ∧
      Rows.written r (fun _ => "x") = [[],["x"],[]] ∧
      exposure.rows.Exposure.gate a.exposure a.program id = .ok (.Before 1#usize) ∧
      Rows.Observation a.exposure (fun _ => "x") (missingTree i) (.Before 1#usize) := by
  simp only [Look.rootRows,Look.bind_iff,Look.massert_iff,Look.given_iff,Look.empty_iff,Look.lone_iff,
    Look.ok_iff] at h
  obtain ⟨_,h1,id,h2,f,h3,_,_,y,h5,_,h6,r,h7,_,h8,t,h9,q,h10,_,rfl,_,h12,e,h13,ns,h14,_,n1,m,n2,_,rfl,_,n3,_,
    h15,gate,h16,_,h17,_⟩ := h
  obtain ⟨w,params⟩ := Look.binder_view h5 k (word := fun _ => "x") rfl
  have names : Rows.written e (fun _ => "x") = [[],["x"],[]] := by
    unfold Rows.written; rw [Look.three_ok h14]; simp [n1,n2,n3]
  refine ⟨id,f.1.identity.val,e,Look.admitted_ok h1,h2,?_,h13,names,by rw [h16,Look.before_ok h17],
    observed h13 h15 names _⟩
  refine Look.frame_view h3 params (by rw [h6]; exact .members_nil) ?_
  rw [Look.three_ok h7]
  exact .cons (Look.numeral_view h8 v1) (.cons (Look.parameter_view h9 h10 w)
    (.cons (Look.numeral_view h12 v0) .nil))

private theorem frame_ok {g : graph.Graph} {i : graph.Instance}
    {r : graph.Algorithm × alloc.vec.Vec graph.Pattern × alloc.vec.Vec graph.Node}
    (h : Look.frame g i = ok r) : g.bodies.val[i.val]? = some r.1 := by
  simp only [Look.frame,Look.bind_iff,Look.nth_iff,Look.ok_iff] at h
  obtain ⟨a,h1,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact h1

theorem silent_ok {t : Slice U16} {a : Analysis} (h : Look.silent t = ok a) :
    ∃ out, katlang_kernel.run t = ok out ∧ out.execution = none ∧ out.input = a := by
  simp only [Look.silent,Look.bind_iff,Look.absent_iff,Look.ok_iff] at h
  obtain ⟨out,h1,_,h2,h3⟩ := h
  exact ⟨out,h1,h2,h3⟩

theorem deniedGraph_ok {ng np nx : Slice U16} {one zero : graph.Number} {a : Analysis} {cap : Nat}
    {ds es : List diagnostics.Diagnostic} {ls : List reports.Notice} {u : Unit}
    (h : Look.deniedGraph ng np nx one zero a ds es ls = ok u) (kg : ng.val = RustM2.Encoding.units "G")
    (kp : np.val = RustM2.Encoding.units "P") (kx : nx.val = RustM2.Encoding.units "x")
    (v1 : Heads.Integer one 1) (v0 : Heads.Integer zero 0)
    (sum : Reporting.Summary a.reports es ls (min cap 1000)) : ∃ id spell r g p mg mp,
      a.root = some id ∧ Required.Charge a true ∧ (∃ n, Required.DeniedAt a cap "P" n) ∧
      Rows.Decodes a.exposure a.program id spell (deniedTree r g p mg mp) := by
  simp only [Look.deniedGraph,Look.bind_iff,Look.massert_iff,Look.given_iff,Look.empty_iff,Look.lone_iff] at h
  obtain ⟨id,h1,f,h2,_,h3,dg,h4,_,h5,_,h6,n,h7,o,h8,x,h9,dp,h10,_,h11,q,h12,_,q1,_,q2,_,q3,b,h13,z,h14,_,h15,
    _,h16,_,d1,_,d2,_,d3,h17⟩ := h
  obtain ⟨g1,g2,g3,g4,g5⟩ := Look.declared_ok h4 kg
  obtain ⟨p1,p2,p3,p4,p5⟩ := Look.declared_ok h10 kp
  let word : graph.Name → String := fun n => if n = dg.2.1.name then "G" else if n = dp.2.1.name then "P" else "x"
  have eg : word dg.2.1.name = "G" := ite_eq_left rfl
  have ep : word dp.2.1.name = "P" := (ite_eq_right fun e => d1 e.symm).trans (ite_eq_left rfl)
  have ex : word x = "x" := (ite_eq_right fun e => d2 e.symm).trans (ite_eq_right fun e => d3 e.symm)
  obtain ⟨wx,params⟩ := Look.binder_view h9 kx ex
  have wg : HostTree.Worded a.program word dg.2.1.name := by unfold HostTree.Worded; rw [eg]; exact g4
  have wp : HostTree.Worded a.program word dp.2.1.name := by unfold HostTree.Worded; rw [ep]; exact p4
  have rg : (Rows.reads a.exposure)[dg.1.val]? = some (Rows.permissions dg.2.2) := by
    unfold Rows.reads; rw [List.getElem?_map,g5]; rfl
  have rp : (Rows.reads a.exposure)[dp.1.val]? = some (Rows.permissions dp.2.2) := by
    unfold Rows.reads; rw [List.getElem?_map,p5]; rfl
  obtain ⟨propG,knownG⟩ := exported_property word dg.1 dg.2.1 h6
    (.mk none [.capture ⟨word x,.normal⟩] [] [HostTree.property word dp.1 dp.2.1 (some (Rows.permissions dp.2.2))
      (.mk none [] [] [] [.binary .add (.param (word x)) (.num 1)] (HostTree.stamp b))] [.num 0]
      (HostTree.stamp o.1))
  obtain ⟨propP,knownP⟩ := captured_property word dp.1 dp.2.1 h12
    (.mk none [] [] [] [.binary .add (.param (word x)) (.num 1)] (HostTree.stamp b))
  have inner := Look.inside_view h13 (acc := Rows.reads a.exposure) wx v1
  have outer : HostTree.View a.program (Rows.reads a.exposure) word (.body dg.2.1.body) _ :=
    Look.frame_view h8 params (by
      rw [p1]; exact .members_cons p2 wp (by rw [rp]; exact knownP _ (by rw [q1]; exact wx)) inner .members_nil)
      (by rw [h14]; exact .cons (Look.numeral_view h15 v0) .nil)
  have top : HostTree.View a.program (Rows.reads a.exposure) word (.body id) _ :=
    Look.frame_view h2 (by rw [h3]; exact .nil) (by
      rw [g1]; exact .members_cons g2 wg (by rw [rg]; exact knownG _) outer .members_nil)
      (by rw [h7]; exact .cons (Look.path_view h16 wg wp) .nil)
  refine ⟨id,word,f.1.identity.val,o.1.identity.val,b.identity.val,dg.1.val,dp.1.val,h1,?_,
    ⟨n,Look.deniedAt_ok h17 kp sum⟩,?_⟩
  · refine ⟨id,dg.1,dg.2.1.body,dp.1,dp.2.1.body,dp.2.2,h1,?_,?_,p5,q,h12,q2,q3,by rw [q1]; exact Look.binder_word h9 kx⟩
    · exact ⟨f.1,dg.2.1,frame_ok h2,by rw [g1]; exact List.mem_singleton_self _,g2,g3,rfl,g4⟩
    · exact ⟨o.1,dp.2.1,frame_ok h8,by rw [p1]; exact List.mem_singleton_self _,p2,p3,rfl,p4⟩
  · rw [rg,rp,propG,propP,eg,ep,q1,ex,h5,h11,q3] at top
    exact top

end RustM4.SourceRuns
