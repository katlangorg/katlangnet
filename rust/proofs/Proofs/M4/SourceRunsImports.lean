import Proofs.M4.SourceRunsChecks

/-! Two loaded modules under two direct holders, in both orders of the table. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

/-- A direct holder of a loaded module with one public member. -/
def installed (g : graph.Graph) (root : graph.Instance) (i : Usize) (unit : graph.Unit)
    (s : modules.source.Source) (holder url out : Slice U16) :
    Result (graph.Member × graph.Instance) := do
  let m ← member g root i holder
  spells g s.url url
  massert (s.completed = true)
  let r ← given s.root
  massert (r = m.2)
  let b ← nth g.bodies m.2
  let u ← given b.module
  massert (u = unit)
  let k ← lone b.properties
  let p ← nth g.members k
  massert (p.owner = m.2)
  massert (p.public = true)
  spells g p.name out
  let x ← given p.site
  massert (x.unit = unit)
  ok m

private theorem installed_ok {g : graph.Graph} {root : graph.Instance} {i : Usize} {unit : graph.Unit}
    {s : modules.source.Source} {holder url out : Slice U16} {m : graph.Member × graph.Instance}
    (h : installed g root i unit s holder url out = ok m) {sh su so : String}
    (hh : holder.val = RustM2.Encoding.units sh) (hu : url.val = RustM2.Encoding.units su)
    (ho : out.val = RustM2.Encoding.units so) : Required.Installed g m.1 root m.2 unit s sh su so := by
  simp only [installed,bind_iff,massert_iff,given_iff,nth_iff,lone_iff,ok_iff] at h
  obtain ⟨n,h1,_,h2,_,h3,r,h4,_,rfl,b,h5,u,h6,_,rfl,k,h7,p,h8,_,h9,_,h10,_,h11,x,h12,_,h13,rfl⟩ := h
  exact ⟨member_ok h1 hh,spelled_ok h2 hu,h3,h4,b,k,p,x,h5,h6,h7,h8,h9,h10,spelled_ok h11 ho,h12,h13⟩

/-- Both holders, their sources and their splices. -/
def imports (na nb ua ub ex ey : Slice U16) (a : Analysis) (_ds es : List diagnostics.Diagnostic)
    (ls : List reports.Notice) : Result Unit := do
  admitted a.admission
  massert (a.modules.published = true)
  nil es
  nil ls
  let root ← given a.root
  let w ← nth a.program.bodies root
  let keys ← pair w.properties
  let s ← pair a.modules.sources
  let q ← pair a.modules.requests
  massert (q.1 = s.1.url)
  massert (q.2 = s.2.url)
  let p ← pair a.modules.splices
  massert (p.1.unit = 1#usize)
  massert (p.2.unit = 2#usize)
  massert (¬ p.1.written = p.2.written)
  massert (p.1.owner = 0#usize)
  massert (p.2.owner = 0#usize)
  massert (p.1.cached = false)
  massert (p.2.cached = false)
  let x ← installed a.program root 0#usize p.1.unit s.1 na ua ex
  let y ← installed a.program root 1#usize p.2.unit s.2 nb ub ey
  massert (x.1 = keys.1)
  massert (y.1 = keys.2)
  massert (¬ x.2 = y.2)

private theorem imports_ok {na nb ua ub ex ey : Slice U16} {a : Analysis} {cap : Nat}
    {ds es : List diagnostics.Diagnostic} {ls : List reports.Notice} {u : Unit}
    (h : imports na nb ua ub ex ey a ds es ls = ok u)
    (sum : Reporting.Summary a.reports es ls (min cap 1000))
    (k1 : na.val = RustM2.Encoding.units "A") (k2 : nb.val = RustM2.Encoding.units "B")
    (k3 : ua.val = RustM2.Encoding.units "a") (k4 : ub.val = RustM2.Encoding.units "b")
    (k5 : ex.val = RustM2.Encoding.units "X") (k6 : ey.val = RustM2.Encoding.units "Y") :
    Required.TwoImports a := by
  simp only [imports,bind_iff,massert_iff,nil_iff,given_iff,nth_iff,pair_iff] at h
  obtain ⟨_,h1,_,h2,_,rfl,_,rfl,root,h5,w,h6,keys,h7,s,h8,q,h9,_,q1,_,q2,p,h10,_,p1,_,p2,_,p3,_,p4,_,p5,_,
    p6,_,p7,x,hx,y,hy,_,x1,_,y1,ne⟩ := h
  refine ⟨admitted_ok h1,h2,sum.total,root,w,keys.1,keys.2,s.1,s.2,x.2,y.2,p.1,p.2,h5,h6,h7,h8,
    by rw [h9,q1,q2],h10,p1,p2,p3,p4,p5,p6,p7,ne,?_,?_⟩
  · rw [← x1]; exact installed_ok hx k1 k3 k5
  · rw [← y1]; exact installed_ok hy k2 k4 k6

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.imports

copy_text imports_a := "A"
copy_text imports_b := "B"
copy_text imports_url_a := "a"
copy_text imports_url_b := "b"
copy_text imports_x := "X"
copy_text imports_y := "Y"
copy_text imports_text := "A = load('a')\nB = load('b')\nA.X, B.Y"
copy_text imports_left := "public X = 1"
copy_text imports_right := "public Y = 2"

namespace RustM4.SourceRuns

open katlang_kernel

/-- A resource without another address, in the copy. -/
noncomputable def resource' (url text : List Nat) : KernelRuns.modules.source.Resource :=
  ⟨Vect.of url,Vect.empty,.Source (Vect.of text)⟩

private theorem one_resource {url text : String} {u t : List Nat} (hu : Spelled url u) (ht : Spelled text t)
    (su : u.length ≤ 4294967295) (st : t.length ≤ 4294967295) :
    ∃ r : modules.source.Resource, Required.Provided r url text ∧
      KernelRuns.modules.source.Resource.same (resource' u t) r := by
  obtain ⟨vu,eu,ku⟩ := stored hu su
  obtain ⟨vt,et,kt⟩ := stored ht st
  obtain ⟨va,ea,ka⟩ := vector (R := Vec Num) .nil (by decide)
  exact ⟨⟨vu,va,.Source vt⟩,⟨eu,ea,vt,rfl,et⟩,.mk _ _ ku _ _ ka _ _ (.Source _ _ kt)⟩

/-- A table with two resources, in the copy. -/
noncomputable def couple' (x y : KernelRuns.modules.source.Resource) : KernelRuns.modules.source.Inputs :=
  ⟨Vect.of [x,y],limits'⟩

private theorem two_table {x' y' : KernelRuns.modules.source.Resource} {x y : modules.source.Resource}
    (hx : KernelRuns.modules.source.Resource.same x' x) (hy : KernelRuns.modules.source.Resource.same y' y) :
    ∃ table : modules.source.Inputs, table.resources.val = [x,y] ∧
      table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      KernelRuns.modules.source.Inputs.same (couple' x' y') table := by
  obtain ⟨v,e,k⟩ := vector (.cons _ _ hx _ _ (.cons _ _ hy _ _ .nil)) (Nat.le_of_ble_eq_true rfl)
  exact ⟨⟨v,_⟩,e,rfl,.mk _ _ k _ _ limits_same⟩

noncomputable def importRun (x y : KernelRuns.modules.source.Resource) : Prop :=
  seen (loading KernelRuns.text.imports_text 1000 (couple' x y))
    (KernelRuns.Look.imports (Vect.of KernelRuns.text.imports_a) (Vect.of KernelRuns.text.imports_b)
      (Vect.of KernelRuns.text.imports_url_a) (Vect.of KernelRuns.text.imports_url_b)
      (Vect.of KernelRuns.text.imports_x) (Vect.of KernelRuns.text.imports_y)) =
      some (least 1000 1000,least 1000 1000)

private theorem import_forward : importRun
    (resource' KernelRuns.text.imports_url_a KernelRuns.text.imports_left)
    (resource' KernelRuns.text.imports_url_b KernelRuns.text.imports_right) := by by_running
private theorem import_backward : importRun
    (resource' KernelRuns.text.imports_url_b KernelRuns.text.imports_right)
    (resource' KernelRuns.text.imports_url_a KernelRuns.text.imports_left) := by by_running

/-- The first clause of `SourceLookup`. -/
theorem two_imports : ∀ reversed : Bool, ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation,
    ∃ table : modules.source.Inputs, ∃ left right a,
      t.val = RustM2.Encoding.units "A = load('a')\nB = load('b')\nA.X, B.Y" ∧ ops.val = [] ∧
      Required.Provided left "a" "public X = 1" ∧ Required.Provided right "b" "public Y = 2" ∧
      table.resources.val = (if reversed then [right,left] else [left,right]) ∧
      table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t 1000#usize .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.TwoImports a := by
  intro reversed
  obtain ⟨na,k1,s1⟩ := submitted KernelRuns.text.imports_a.same (by decide)
  obtain ⟨nb,k2,s2⟩ := submitted KernelRuns.text.imports_b.same (by decide)
  obtain ⟨ua,k3,s3⟩ := submitted KernelRuns.text.imports_url_a.same (by decide)
  obtain ⟨ub,k4,s4⟩ := submitted KernelRuns.text.imports_url_b.same (by decide)
  obtain ⟨ex,k5,s5⟩ := submitted KernelRuns.text.imports_x.same (by decide)
  obtain ⟨ey,k6,s6⟩ := submitted KernelRuns.text.imports_y.same (by decide)
  have agree := KernelRuns.Look.imports.same _ _ s1 _ _ s2 _ _ s3 _ _ s4 _ _ s5 _ _ s6
  obtain ⟨x,hx,sx⟩ := submitted KernelRuns.text.imports_text.same KernelRuns.text.imports_text.small
  obtain ⟨ops,ho,so⟩ := operations
  obtain ⟨left,pl,sl⟩ := one_resource KernelRuns.text.imports_url_a.same KernelRuns.text.imports_left.same
    KernelRuns.text.imports_url_a.small KernelRuns.text.imports_left.small
  obtain ⟨right,pr,sr⟩ := one_resource KernelRuns.text.imports_url_b.same KernelRuns.text.imports_right.same
    KernelRuns.text.imports_url_b.small KernelRuns.text.imports_right.small
  cases reversed with
  | false =>
    obtain ⟨table,e1,e2,st⟩ := two_table sl sr
    obtain ⟨a,y,run,ds,es,ls,_,sum,h⟩ := seen_same (loading_same sx 1000#usize so st) agree import_forward
    exact ⟨x,ops,table,left,right,a,hx,ho,pl,pr,e1,e2,run,Look.imports_ok h sum k1 k2 k3 k4 k5 k6⟩
  | true =>
    obtain ⟨table,e1,e2,st⟩ := two_table sr sl
    obtain ⟨a,y,run,ds,es,ls,_,sum,h⟩ := seen_same (loading_same sx 1000#usize so st) agree import_backward
    exact ⟨x,ops,table,left,right,a,hx,ho,pl,pr,e1,e2,run,Look.imports_ok h sum k1 k2 k3 k4 k5 k6⟩

end RustM4.SourceRuns
