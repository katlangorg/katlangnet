import Proofs.M4.SourceRunsRefused

/-! A failed member read inside a selected body. The report names the edge
that failed, and only a real extension charges the owner's parameter. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

def plus (t : graph.Term) : Result (graph.Node × graph.Node) :=
  match t with
  | .Binary .Plus l r => ok (l,r)
  | _ => fail .panic

theorem plus_ok {t : graph.Term} {r : graph.Node × graph.Node} (h : plus t = ok r) :
    t = .Binary .Plus r.1 r.2 := by
  unfold plus at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def branch (r : structure.Route) : Result graph.Instance :=
  match r with
  | .BranchOnly i => ok i
  | _ => fail .panic

theorem branch_ok {r : structure.Route} {i : graph.Instance} (h : branch r = ok i) : r = .BranchOnly i := by
  unfold branch at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def extended (r : structure.Route) : Result structure.Miss :=
  match r with
  | .Extension m => ok m
  | _ => fail .panic

theorem extended_ok {r : structure.Route} {m : structure.Miss} (h : extended r = ok m) :
    r = .Extension m := by
  unfold extended at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def failure (r : structure.Route) : Result Unit :=
  match r with
  | .Failure => ok ()
  | _ => fail .panic

theorem failure_ok {r : structure.Route} {u : Unit} (h : failure r = ok u) : r = .Failure := by
  unfold failure at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

def alike (x y : graph.Site) : Result Unit := do
  massert (x.unit = y.unit)
  massert (x.span.start = y.span.start)
  massert (x.span.end = y.span.end)

private theorem alike_ok {x y : graph.Site} {u : Unit} (h : alike x y = ok u) : x = y := by
  obtain ⟨x1,⟨x2,x3⟩⟩ := x
  obtain ⟨y1,⟨y2,y3⟩⟩ := y
  simp only [alike,bind_iff,massert_iff] at h
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  rfl

/-- A denied read: its place and its details. -/
def denied (n : reports.Notice) : Result (graph.Site × exposure.checks.Denied) :=
  match n with
  | ⟨.Exposure,some s,.Denied d,.Error⟩ => ok (s,d)
  | _ => fail .panic

private theorem denied_ok {n : reports.Notice} {r : graph.Site × exposure.checks.Denied}
    (h : denied n = ok r) :
    n = ⟨.Exposure,some r.1,.Denied r.2,.Error⟩ := by
  unfold denied at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def deniedAt (n : graph.Node) (key : Slice U16) (a : Analysis)
    (es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  massert (a.document.diagnostics.errors = 0#usize)
  nil es
  absent a.admission
  let r ← one ls
  let d ← denied r
  massert (d.2.read = n)
  spells a.program d.2.name key
  let e ← nth a.program.nodes d.2.read
  let s ← given e.site
  alike s d.1

theorem deniedAt_ok {n : graph.Node} {key : Slice U16} {a : Analysis} {cap : Nat}
    {es : List diagnostics.Diagnostic} {ls : List reports.Notice} {u : Unit}
    (h : deniedAt n key a es ls = ok u) {s : String} (k : key.val = RustM2.Encoding.units s)
    (sum : Reporting.Summary a.reports es ls (min cap 1000)) : Required.DeniedAt a cap s n := by
  simp only [deniedAt,bind_iff,massert_iff,nil_iff,absent_iff,one_iff,nth_iff,given_iff] at h
  obtain ⟨_,h1,_,rfl,_,h2,r,rfl,d,h3,_,h4,_,h5,e,h6,t,h7,h8⟩ := h
  cases denied_ok h3
  cases alike_ok h8
  exact ⟨by rw [h1]; rfl,h2,d.2,e,h4,spelled_ok h5 k,h6,by rw [h7]; exact sum⟩

/-- A stored dot edge with this member. The result is its receiver and its route. -/
def edge (dot : graph.Node) (key : Slice U16) (a : Analysis) : Result (graph.Node × structure.Route) := do
  let t ← term a.program dot
  let d ← dotted t
  spells a.program d.2.1 key
  let e ← nth a.program.nodes d.2.2.2
  let n ← read e.term
  massert (n = d.2.1)
  let s ← given e.site
  alike s d.2.2.1
  let place ← nth a.map.places dot
  ok (d.1,place.route)

theorem edge_ok {dot : graph.Node} {key : Slice U16} {a : Analysis} {r : graph.Node × structure.Route}
    (h : edge dot key a = ok r) {s : String} (k : key.val = RustM2.Encoding.units s) :
    Required.StoredDot a dot r.1 s r.2 := by
  simp only [edge,bind_iff,massert_iff,nth_iff,given_iff,ok_iff] at h
  obtain ⟨t,h1,d,h2,_,h3,e,h4,n,h5,_,rfl,x,h6,_,h7,place,h8,rfl⟩ := h
  cases alike_ok h7
  have t1 := term_ok h1
  rw [dotted_ok h2] at t1
  exact ⟨d.2.1,d.2.2.1,d.2.2.2,e,place,t1,spelled_ok h3 k,h4,read_ok h5,h6,h8,rfl⟩

/-- The members `G` and `P`: the root, the owner, the body and what the body requires. -/
def entry (g p : Slice U16) (a : Analysis) :
    Result (graph.Instance × graph.Instance × graph.Instance × alloc.vec.Vec exposure.Requirement) := do
  let root ← given a.root
  let m ← member a.program root 0#usize g
  let q ← member a.program m.2 1#usize p
  let req ← nth a.exposure.members q.1
  ok (root,m.2,q.2,req)

theorem entry_ok {g p : Slice U16} {a : Analysis}
    {r : graph.Instance × graph.Instance × graph.Instance × alloc.vec.Vec exposure.Requirement}
    (h : entry g p a = ok r) (hg : g.val = RustM2.Encoding.units "G") (hp : p.val = RustM2.Encoding.units "P") :
    ∃ k q, a.root = some r.1 ∧ Required.member a.program r.1 "G" k r.2.1 ∧
      Required.member a.program r.2.1 "P" q r.2.2.1 ∧ a.exposure.members.val[q.val]? = some r.2.2.2 := by
  simp only [entry,bind_iff,nth_iff,given_iff,ok_iff] at h
  obtain ⟨root,h1,m,h2,q,h3,req,h4,rfl⟩ := h
  exact ⟨m.1,q.1,h1,member_ok h2 hg,member_ok h3 hp,h4⟩

/-- The dot edge on the left of the one row of this body. -/
def summand (body : graph.Instance) (a : Analysis) : Result (graph.Node × graph.Node) := do
  let b ← nth a.program.bodies body
  let out ← single a.program b.output
  let t ← term a.program out
  plus t

theorem summand_ok {body : graph.Instance} {a : Analysis} {r : graph.Node × graph.Node}
    (h : summand body a = ok r) : ∃ b out, a.program.bodies.val[body.val]? = some b ∧
      Required.single a.program b.output out ∧ Required.term a.program out (.Binary .Plus r.1 r.2) := by
  simp only [summand,bind_iff,nth_iff] at h
  obtain ⟨b,h1,out,h2,t,h3,h4⟩ := h
  have t1 := term_ok h3
  rw [plus_ok h4] at t1
  exact ⟨b,out,h1,single_ok h2,t1⟩

/-- `Fam.Q`: the member exists in a clause only. -/
def direct (g p q : Slice U16) (a : Analysis) (_ds es : List diagnostics.Diagnostic)
    (ls : List reports.Notice) : Result Unit := do
  let r ← entry g p a
  empty r.2.2.2
  let s ← summand r.2.2.1 a
  let e ← edge s.1 q a
  let _family ← branch e.2
  deniedAt s.1 q a es ls

/-- `Fam.Hidden.Q`: the inner edge fails, and the report points at it. -/
def inner (g p q hidden : Slice U16) (a : Analysis) (_ds es : List diagnostics.Diagnostic)
    (ls : List reports.Notice) : Result Unit := do
  let r ← entry g p a
  empty r.2.2.2
  let s ← summand r.2.2.1 a
  let e ← edge s.1 q a
  failure e.2
  let f ← edge e.1 hidden a
  let _family ← branch f.2
  deniedAt e.1 hidden a es ls

/-- `1.Q`: the extension reads `Q`, so `P` requires the owner's `x`. -/
def outer (g p q x : Slice U16) (a : Analysis) (_ds es : List diagnostics.Diagnostic)
    (ls : List reports.Notice) : Result Unit := do
  let r ← entry g p a
  let need ← lone r.2.2.2
  massert (need.owner = r.2.1)
  massert (need.depth = 0#usize)
  spells a.program need.name x
  let s ← summand r.2.2.1 a
  let e ← edge s.1 q a
  let _miss ← extended e.2
  let head ← nth a.program.bodies r.1
  let final ← single a.program head.output
  deniedAt final p a es ls

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.direct RustM4.SourceRuns.Look.inner RustM4.SourceRuns.Look.outer

copy_text name_p := "P"
copy_text name_q := "Q"
copy_text name_x := "x"
copy_text name_hidden := "Hidden"
copy_text path_direct := RustM4.Required.failedRead "Q" "Fam.Q"
copy_text path_inner := RustM4.Required.failedRead "Hidden" "Fam.Hidden.Q"
copy_text path_outer := RustM4.Required.failedRead "Hidden" "1.Q"
