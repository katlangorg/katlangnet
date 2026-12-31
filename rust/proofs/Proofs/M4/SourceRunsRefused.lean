import Proofs.M4.SourceRunsChecks

/-! Checks of a program that is refused before any request. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

/-- The clause `G` of the pending body, with the one report. -/
def refused (start finish i : Usize) (g : Slice U16) (a : Analysis)
    (es : List diagnostics.Diagnostic) (ls : List reports.Notice) :
    Result (graph.Instance × reports.detection.Issue) := do
  idle a es false
  let b ← lone a.modules.deferred
  let issue ← located a ls start finish
  let m ← member a.program b.body i g
  ok (m.2,issue)

/-- The same for a clause inside another declaration. -/
def nested (start finish i j : Usize) (outer g : Slice U16) (a : Analysis)
    (es : List diagnostics.Diagnostic) (ls : List reports.Notice) :
    Result (graph.Instance × reports.detection.Issue) := do
  idle a es false
  let b ← lone a.modules.deferred
  let issue ← located a ls start finish
  let o ← member a.program b.body i outer
  let m ← member a.program o.2 j g
  ok (m.2,issue)

/-- The owner misses this name. An edge stands for a dotted read. -/
def lacks (r : graph.Instance × reports.detection.Issue) (g : graph.Graph) (t : Slice U16) (dot : Bool) :
    Result Unit := do
  let q ← undeclared r.2
  massert (q.1 = r.1)
  massert (core.option.Option.is_some q.2.2 = dot)
  spells g q.2.1 t

/-- Two providers of the owner give this name. -/
def doubles (r : graph.Instance × reports.detection.Issue) (g : graph.Graph) (t : Slice U16) :
    Result Unit := do
  let q ← ambiguous r.2
  massert (q.2 = r.1)
  spells g q.1 t

theorem refused_ok {start finish i : Usize} {g : Slice U16} {a : Analysis} {cap : Nat}
    {es : List diagnostics.Diagnostic} {ls : List reports.Notice}
    {r : graph.Instance × reports.detection.Issue} (h : refused start finish i g a es ls = ok r)
    (hg : g.val = RustM2.Encoding.units "G") (sum : Reporting.Summary a.reports es ls (min cap 1000))
    {n w : Nat} (hs : start.val = n) (he : finish.val = n + w) :
    a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧ a.modules.requests.val = [] ∧
      a.modules.splices.val = [] ∧ a.modules.published = false ∧
      ∃ b m, a.modules.deferred.val = [b] ∧ Required.member a.program b.body "G" m r.1 ∧
        Required.LocatedError a cap n w r.2 := by
  simp only [refused,bind_iff,lone_iff,ok_iff] at h
  obtain ⟨_,h1,b,h2,issue,h3,m,h4,rfl⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,rfl⟩ := idle_ok h1
  exact ⟨a1,a2,a3,a4,a5,b,m.1,h2,member_ok h4 hg,located_ok h3 sum hs he⟩

theorem nested_ok {start finish i j : Usize} {o g : Slice U16} {a : Analysis} {cap : Nat}
    {es : List diagnostics.Diagnostic} {ls : List reports.Notice}
    {r : graph.Instance × reports.detection.Issue} (h : nested start finish i j o g a es ls = ok r)
    (ho : o.val = RustM2.Encoding.units "Outer") (hg : g.val = RustM2.Encoding.units "G")
    (sum : Reporting.Summary a.reports es ls (min cap 1000))
    {n w : Nat} (hs : start.val = n) (he : finish.val = n + w) :
    a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧ a.modules.requests.val = [] ∧
      a.modules.splices.val = [] ∧ a.modules.published = false ∧
      ∃ b k outer m, a.modules.deferred.val = [b] ∧ Required.member a.program b.body "Outer" k outer ∧
        Required.member a.program outer "G" m r.1 ∧ Required.LocatedError a cap n w r.2 := by
  simp only [nested,bind_iff,lone_iff,ok_iff] at h
  obtain ⟨_,h1,b,h2,issue,h3,k,h4,m,h5,rfl⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,rfl⟩ := idle_ok h1
  exact ⟨a1,a2,a3,a4,a5,b,k.1,k.2,m.1,h2,member_ok h4 ho,member_ok h5 hg,located_ok h3 sum hs he⟩

theorem lacks_ok {r : graph.Instance × reports.detection.Issue} {g : graph.Graph} {t : Slice U16}
    {dot : Bool} {u : Unit} (h : lacks r g t dot = ok u) {s : String} (k : t.val = RustM2.Encoding.units s) :
    ∃ field, ∃ edge : Option graph.Node, Required.word g field s ∧ edge.isSome = dot ∧
      r.2 = .Undeclared r.1 field edge := by
  simp only [lacks,bind_iff,massert_iff] at h
  obtain ⟨q,h1,_,h2,_,h3,h4⟩ := h
  exact ⟨q.2.1,q.2.2,spelled_ok h4 k,h3,by rw [← h2]; exact undeclared_ok h1⟩

theorem doubles_ok {r : graph.Instance × reports.detection.Issue} {g : graph.Graph} {t : Slice U16}
    {u : Unit} (h : doubles r g t = ok u) {s : String} (k : t.val = RustM2.Encoding.units s) :
    ∃ field, Required.word g field s ∧ r.2 = .Ambiguous field r.1 := by
  simp only [doubles,bind_iff,massert_iff] at h
  obtain ⟨q,h1,_,h2,h3⟩ := h
  exact ⟨q.1,spelled_ok h3 k,by rw [← h2]; exact ambiguous_ok h1⟩

/-- A pending module alone leaves the program admitted. The result names the pending clause. -/
def waits (a : Analysis) (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) :
    Result graph.Instance := do
  idle a es true
  massert (a.provisional = false)
  let pending ← lone a.modules.deferred
  admitted a.admission
  nil ls
  ok pending.body

theorem waits_ok {a : Analysis} {ds es : List diagnostics.Diagnostic} {ls : List reports.Notice}
    {id : graph.Instance} (h : waits a ds es ls = ok id) :
    a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧ a.modules.requests.val = [] ∧
      a.modules.splices.val = [] ∧ a.modules.published = true ∧ es = [] ∧ a.provisional = false ∧
      a.admission = some .Admitted ∧ ls = [] ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧ pending.body = id := by
  simp only [waits,bind_iff,massert_iff,lone_iff,nil_iff,ok_iff] at h
  obtain ⟨_,h1,_,h2,q,h3,_,h4,_,h5,h6⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := idle_ok h1
  exact ⟨a1,a2,a3,a4,a5,a6,h2,admitted_ok h4,h5,q,h3,h6⟩

/-! ### The selected clause -/

/-- The selection belongs to this clause and requested this address only. -/
def picked (id : graph.Instance) (url : Slice U16) (b : Analysis) : Result Unit := do
  let c ← given b.clause
  massert (c = id)
  let n ← lone b.modules.requests
  spells b.program n url

theorem picked_ok {id : graph.Instance} {url : Slice U16} {b : Analysis} {u : Unit}
    (h : picked id url b = ok u) {s : String} (k : url.val = RustM2.Encoding.units s) :
    b.clause = some id ∧ ∃ n, b.modules.requests.val = [n] ∧ Required.word b.program n s := by
  simp only [picked,bind_iff,given_iff,massert_iff,lone_iff] at h
  obtain ⟨c,h1,_,rfl,n,h2,h3⟩ := h
  exact ⟨h1,n,h2,spelled_ok h3 k⟩

/-- The module supplies the name, and the clause is admitted. -/
def settled (url : Slice U16) (id : graph.Instance) (b : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  picked id url b
  admitted b.admission
  nil es
  nil ls

theorem settled_ok {url : Slice U16} {id : graph.Instance} {b : Analysis}
    {ds es : List diagnostics.Diagnostic} {ls : List reports.Notice} {u : Unit}
    (h : settled url id b ds es ls = ok u) {s : String} (k : url.val = RustM2.Encoding.units s) :
    (b.clause = some id ∧ ∃ n, b.modules.requests.val = [n] ∧ Required.word b.program n s) ∧
      b.admission = some .Admitted ∧ es = [] ∧ ls = [] := by
  simp only [settled,bind_iff,nil_iff] at h
  obtain ⟨_,h1,_,h2,_,h3,h4⟩ := h
  exact ⟨picked_ok h1 k,admitted_ok h2,h3,h4⟩

/-- The module does not supply the name. -/
def unsettled (start finish : Usize) (url foo : Slice U16) (dot : Bool) (id : graph.Instance) (b : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  picked id url b
  nil es
  let issue ← located b ls start finish
  let q ← undeclared issue
  massert (core.option.Option.is_some q.2.2 = dot)
  spells b.program q.2.1 foo

/-- Two public declarations of different providers give the name. -/
def conflict (start finish : Usize) (foo : Slice U16) (a : Analysis) (ls : List reports.Notice) :
    Result Unit := do
  let issue ← located a ls start finish
  let q ← ambiguous issue
  spells a.program q.1 foo
  let opened ← nth a.facts.summaries q.2
  let p ← pair opened.providers
  massert (¬ p.1.key = p.2.key)
  let b ← nth a.program.bodies p.1.key
  let left ← nth b.properties 0#usize
  let x ← nth a.program.members left
  massert (x.owner = p.1.key)
  massert (x.name = q.1)
  massert (x.public = true)
  let c ← nth a.program.bodies p.2.key
  let right ← nth c.properties 0#usize
  let y ← nth a.program.members right
  massert (y.owner = p.2.key)
  massert (y.name = q.1)
  massert (y.public = true)

theorem conflict_ok {start finish : Usize} {foo : Slice U16} {a : Analysis} {cap : Nat}
    {ls : List reports.Notice} {u : Unit} (h : conflict start finish foo a ls = ok u)
    (hf : foo.val = RustM2.Encoding.units "foo") (sum : Reporting.Summary a.reports [] ls (min cap 1000))
    {row : String} {dot : Bool}
    (hs : start.val = (RustM2.Encoding.units (Required.beforeAmbiguity row dot)).length)
    (he : finish.val = (RustM2.Encoding.units (Required.beforeAmbiguity row dot)).length + 3) :
    Required.AmbiguousAt a cap row dot := by
  simp only [conflict,bind_iff,massert_iff,nth_iff,pair_iff] at h
  obtain ⟨issue,h1,q,h2,_,h3,opened,h4,p,h5,_,h6,b,h7,left,h8,x,h9,_,h10,_,h11,_,h12,c,h13,right,h14,
    y,h15,_,h16,_,h17,h18⟩ := h
  have at_ := located_ok h1 sum hs he
  rw [ambiguous_ok h2] at at_
  exact ⟨q.1,q.2,spelled_ok h3 hf,at_,opened,p.1,p.2,left,x,h4,h5,h6,h9,h10,h11,h12,right,y,h15,h16,h17,h18⟩

/-- The first program has a fixed conflict. -/
def clashes (start finish : Usize) (foo : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  idle a es false
  massert (a.provisional = false)
  let _pending ← lone a.modules.deferred
  conflict start finish foo a ls

/-- The selected clause has a conflict. -/
def clashed (start finish : Usize) (url foo : Slice U16) (id : graph.Instance) (b : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  picked id url b
  nil es
  conflict start finish foo b ls

/-- A marker that does nothing, by its name. -/
def marked (start finish : Usize) (foo : Slice U16) (enclosing : Bool) (a : Analysis)
    (ls : List reports.Notice) : Result Unit := do
  let issue ← located a ls start finish
  let f ← graced issue enclosing
  spells a.program f foo

theorem marked_ok {start finish : Usize} {foo : Slice U16} {enclosing : Bool} {a : Analysis} {cap : Nat}
    {ls : List reports.Notice} {u : Unit} (h : marked start finish foo enclosing a ls = ok u)
    (hf : foo.val = RustM2.Encoding.units "foo") (sum : Reporting.Summary a.reports [] ls (min cap 1000))
    {kind : Required.MarkerScope}
    (hs : start.val = (RustM2.Encoding.units (Required.beforeGrace kind)).length)
    (he : finish.val = (RustM2.Encoding.units (Required.beforeGrace kind)).length + 4) :
    Required.GraceAt a cap kind enclosing := by
  simp only [marked,bind_iff] at h
  obtain ⟨issue,h1,f,h2,h3⟩ := h
  have at_ := located_ok h1 sum hs he
  rw [graced_ok h2] at at_
  exact ⟨f,spelled_ok h3 hf,at_⟩

/-- The first program has a useless marker. -/
def marks (start finish : Usize) (foo : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  idle a es false
  let _pending ← lone a.modules.deferred
  marked start finish foo false a ls

/-- The selected clause has a useless marker. -/
def markedAfter (start finish : Usize) (url foo : Slice U16) (enclosing : Bool) (id : graph.Instance)
    (b : Analysis) (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  picked id url b
  nil es
  marked start finish foo enclosing b ls

def earlyAbsent (start finish i : Usize) (g foo : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  let r ← refused start finish i g a es ls
  lacks r a.program foo false

def earlyDouble (start finish i : Usize) (g foo : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  let r ← refused start finish i g a es ls
  doubles r a.program foo

def earlyLoad (start finish i : Usize) (g : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  let r ← refused start finish i g a es ls
  unbound r.2

def innerAbsent (start finish i j : Usize) (outer g foo : Slice U16) (dot : Bool) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  let r ← nested start finish i j outer g a es ls
  lacks r a.program foo dot

def innerDouble (start finish i j : Usize) (outer g foo : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  let r ← nested start finish i j outer g a es ls
  doubles r a.program foo

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.earlyAbsent RustM4.SourceRuns.Look.earlyDouble
  RustM4.SourceRuns.Look.earlyLoad RustM4.SourceRuns.Look.innerAbsent RustM4.SourceRuns.Look.innerDouble
  RustM4.SourceRuns.Look.waits RustM4.SourceRuns.Look.settled RustM4.SourceRuns.Look.unsettled
  RustM4.SourceRuns.Look.clashes RustM4.SourceRuns.Look.clashed RustM4.SourceRuns.Look.marks
  RustM4.SourceRuns.Look.markedAfter

copy_text name_g := "G"
copy_text name_foo := "foo"
copy_text name_outer := "Outer"
copy_text address := "https://katlang.org/fixed-verdicts/a.kat"
