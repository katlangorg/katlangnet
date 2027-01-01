import Relations.M4.Completion
import Proofs.Driver.Source

/-! A returned alias has lost its physical output. Recover exactly the
one written output through both maps, then check the recorded role,
the declaration identity and the reads of both equations. -/

namespace RustM4.Configured.AliasSurvey

open Aeneas.Std katlang_kernel

abbrev refs (a : Analysis) : Roles.References := ⟨a.scopes,a.facts,a.map⟩

def Root (a : Analysis) (eq : signature.Equation) : Prop :=
  eq.reads.val = [] ∧ ∃ b l recorded,
    a.program.bodies.val[eq.owner.val]? = some b ∧ b.kind = .Inferred ∧
    Ownership.containsRows a.program b.output [] ∧
    a.scopes.levels.val[eq.owner.val]? = some l ∧ l.written.val = [] ∧
    a.selection.system.rows.val[eq.owner.val]? = some recorded ∧ recorded.val = []

def Named (a : Analysis) (n : graph.Node) : Prop :=
  ∃ e spelling u,
    a.program.nodes.val[n.val]? = some e ∧ e.term = .Read spelling ∧
    Roles.Present a.program (refs a) n ∧
    a.selection.system.uses.val[n.val]? = some u ∧ u.role = .Callable ∧
    u.callee = Roles.callee a.program (refs a) n ∧ u.callee.isSome = true

def Transport (a : Analysis) (eq : signature.Equation) : Prop :=
  eq.reads.val = [] ∧ ∃ b l recorded target ref runtime raw p q member,
    a.program.bodies.val[eq.owner.val]? = some b ∧ b.kind = .Alias target ref runtime ∧
    b.assignment = none ∧ Ownership.containsRows a.program b.output [] ∧
    a.scopes.levels.val[eq.owner.val]? = some l ∧ l.ingress = some (.Member member) ∧
    l.written.val = [⟨raw,eq.owner,.Output 0#usize⟩] ∧
    raw.val < a.program.nodes.val.length ∧ target.val < a.program.nodes.val.length ∧
    a.map.places.val[raw.val]? = some p ∧ a.map.places.val[p.detected.val]? = some q ∧
    q.rewritten = target ∧
    a.selection.system.rows.val[eq.owner.val]? = some recorded ∧ recorded.val = [p.detected] ∧
    Named a p.detected

/-- No role input is used to infer the answer to a bare named read. -/
theorem source_alias_survey {a : Analysis} {root other : signature.Equation}
    (eqs : a.selection.system.equations.val = [root,other])
    (first : Root a root) (second : Transport a other) (m : Roles.Inputs) :
    Completion.Survey a.selection a.program (refs a) m := by
  intro k eq read
  have mem := List.mem_of_getElem? read
  rw [eqs,List.mem_cons,List.mem_singleton] at mem
  rcases mem with h | h <;> subst eq
  · obtain ⟨reads,b,l,v,body,kind,out,level,rows,get,record⟩ := first
    refine ⟨b,l,v,body,level,get,?_,?_⟩
    · intro _ _
      refine ⟨[],[],out,?_,record,by simp⟩
      rw [kind,rows]
      exact .none
    · intro _
      rw [reads,record]
      rfl
  · obtain ⟨reads,b,l,v,t,ref,runtime,raw,p,q,member,body,kind,_,out,level,ingress,
      rows,bound,valid,source,detected,result,get,record,e,spelling,u,node,term,ready,use,role,
      callee,_⟩ := second
    refine ⟨b,l,v,body,level,get,?_,?_⟩
    · intro _ _
      refine ⟨[],[(p.detected,.Callable)],out,?_,record,?_⟩
      · rw [kind,rows]
        refine ⟨rfl,valid,⟨raw,p,q,rfl,bound,source,detected,result⟩,?_⟩
        refine Roles.Uses.next (xs := [(p.detected,.Callable)]) (ys := [])
          source ready node ?_ .none
        have atRow : Roles.row a.program (refs a) other.owner l [t] p.detected e.term = .Callable := by
          simp [Roles.row,term,Roles.bare,ingress,rows]
        rw [atRow]
        refine .visit ready node ?_ ?_ ?_
        · simp [Roles.Connected,term]
        · have := RustM3.Driver.platform
          simp
          omega
        · rw [term]
          exact .done
      · intro pair inList
        cases List.mem_singleton.mp inList
        exact ⟨u,use,role,fun _ _ _ => callee⟩
    · intro _
      rw [reads,record]
      simp only [Equations.assemble,Equations.request,use,Option.bind_eq_bind,Option.bind_some,role]
      cases u.callee with
      | none => rfl
      | some i =>
        rw [Option.bind_some]
        cases a.selection.system.signatures.val[i.val]? with
        | none => rfl
        | some s => cases s <;> rfl

end RustM4.Configured.AliasSurvey
