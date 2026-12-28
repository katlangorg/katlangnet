import Relations.M4.Host

/-! The submitted parent sequence determines the entire prefix and
suffix of the registered graph. Identities of ownerless views occupy
fresh body slots. Their declared children keep the handles supplied by
the caller. No exposure analysis is applied to host metadata. -/

namespace RustM4.Host.Registration

open Aeneas.Std katlang_kernel

abbrev Accesses := alloc.vec.Vec host.Access
abbrev Parents := List (host.Level × graph.Patterns)

def count (ps : Parents) := (ps.map fun p => p.1.declarations.val.length).sum

structure Fits (g : graph.Graph) (a : Accesses) (ps : Parents) : Prop where
  levels : g.levels.val.length + ps.length ≤ Usize.max
  views : g.bodies.val.length + ps.length ≤ Usize.max
  keys : g.next_identity.val + ps.length ≤ Usize.max
  members : g.members.val.length + count ps ≤ Usize.max
  metadata : a.val.length + count ps ≤ Usize.max

def property (i : graph.Instance) (x : host.Declaration) : graph.Property :=
  ⟨i,x.name,x.span.map (fun s => ⟨0#usize,s⟩),x.value,x.public,none⟩

def view (key : graph.Identity) (l : host.Level) (ps : graph.Patterns)
    (ids : alloc.vec.Vec graph.Member) : graph.Algorithm :=
  ⟨key,key,none,false,l.parent,.Written,false,ps,l.opens,ids,0#usize,alloc.vec.Vec.new _,none⟩

structure Adds (g : graph.Graph) (a : Accesses) (l : host.Level) (ps : graph.Patterns)
    (t : graph.Graph) (b : Accesses) : Prop where
  frame : t = {g with levels := t.levels, next_identity := t.next_identity, bodies := t.bodies, members := t.members}
  fresh : t.next_identity.val = g.next_identity.val + 1
  entry : ∃ (k : graph.Parent) (i : graph.Instance) (ids : alloc.vec.Vec graph.Member),
    k.val = g.levels.val.length ∧ i.val = g.bodies.val.length ∧
    t.levels.val = g.levels.val ++ [⟨i,some k,none⟩] ∧
    t.bodies.val = g.bodies.val ++ [view g.next_identity l ps ids] ∧
    ids.val.map (·.val) = List.range' g.members.val.length l.declarations.val.length ∧
    t.members.val = g.members.val ++ l.declarations.val.map (property i)
  access : b.val = a.val ++ l.declarations.val.map (·.access)

inductive Packed : graph.Graph → Accesses → Parents → graph.Graph → Accesses → Prop where
  | nil {g a} : Packed g a [] g a
  | more {g a l ps u b rest t c} : Adds g a l ps u b → Packed u b rest t c →
    Packed g a ((l,ps)::rest) t c

end RustM4.Host.Registration
