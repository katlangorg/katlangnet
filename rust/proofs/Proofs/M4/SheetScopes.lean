import Proofs.M4.SheetRebase

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {a : Analysis} {g : graph.Graph} {t : Text} {id : graph.Instance}
  {f : graph.Node → graph.Node} {r : graph.Rows → graph.Rows}
  {d : raw.Document} {base : lower.Region}

theorem scopeRead {i j ds n}
    (linked : CoreView.Linked base t d g) (raw : Fragment.Scope d.tree i ds n)
    (pos : Edge base.bodies i j) :
    ∃ b, g.bodies.val[j.val]? = some b ∧ b.block = false ∧ b.pending = false ∧
      b.module = none ∧ Bundle g b.opens [] ∧
      CoreView.Declarations base t d.tree g j ds b.properties.val ∧
      ∃ item, Bundle g b.output [item] ∧ Edge base.nodes n item := by
  obtain ⟨s,get,plain,opens,decls,row⟩ := raw
  obtain ⟨_,bodies⟩ := linked.shells
  obtain ⟨b,seen,⟨block,inner,output⟩,_,_,noModule,_,clear⟩ := bodies _ _ get
  have atJ : g.bodies.val[j.val]? = some b := by rw [pos];exact seen
  have members := linked.members _ _ get _ _ pos atJ
  rw [decls] at members
  exact ⟨b,atJ,block.trans plain,clear,noModule,noRows linked opens inner,members,
    singleRow linked row output⟩

private theorem ordinary {group : raw.Clauses} {c : raw.Clause} {proc}
    (one : group.branches.val = [c]) (kind : group.grouping = .Ordinary)
    (layout : Arms base group id proc) :
    proc.kind = .Written ∧ Edge base.bodies c.body id ∧
      Edge base.patterns c.parameters proc.parameters := by
  obtain ⟨written,form⟩ := layout
  rw [kind] at form
  obtain ⟨typed,x,arm,body,params⟩ := form
  rw [one,arm] at written
  cases written with
  | cons first _ =>
    exact ⟨typed,by rw [←body];exact first.1,by rw [←params];exact first.2.1⟩

theorem singleClause {k w ms}
    (group : Fragment.Group d.tree k w)
    (decls : CoreView.Declarations base t d.tree g id [.Clauses k] ms) :
    ∃ (m : graph.Member), ∃ p proc c, ms = [m] ∧ g.members.val[m.val]? = some p ∧
      p.site = some ⟨base.unit,w.name⟩ ∧ Word t g p.name w.name ∧ p.marker = none ∧
      g.bodies.val[p.body.val]? = some proc ∧ proc.kind = .Written ∧
      Fragment.Branch d.tree c w ∧ Edge base.bodies c.body p.body ∧
      Edge base.patterns c.parameters proc.parameters := by
  obtain ⟨candidates,c,get,kind,mark,_,one,clause⟩ := group
  cases decls with
  | cons head tail =>
    cases tail
    cases head with
    | group stored front member word read layout _ =>
      cases Option.some.inj (get.symm.trans stored)
      rw [one] at front
      cases List.cons.inj front with
      | intro same _ =>
        cases same
        obtain ⟨typed,owner,headAt⟩ := ordinary one kind layout
        exact ⟨_,_,_,c,rfl,member,by simp [clause.id],by rw [←clause.id];exact word,
          by simp [Heads.At,mark],read,typed,clause,owner,headAt⟩

end RustM4.Sheet
