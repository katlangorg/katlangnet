import Proofs.M4.ScopeQueue

/-! Separate the outstanding size and flattening obligations from
the structural facts about a task. They are required only on the
branches on which the original permission uses them. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

structure Allocation (g : graph.Graph) (s : scope.Scopes) (ts : Jobs)
    (e : scope.Entry) (a : graph.Algorithm) : Prop where
  properties : s.properties.entries.val.length + a.properties.val.length ≤ Usize.max
  captures : ∃ ps, NamesAt g e.signature ps ∧ ps.length < Usize.max ∧
    s.captures.entries.val.length + ps.length ≤ Usize.max
  output : ∃ xs costs, containsRows g a.output xs ∧
    List.Forall₂ (HolderCost g) a.properties.val costs ∧ xs.length + costs.sum ≤ Usize.max
  pending : match a.kind with
    | .Family => ts.length + a.arms.val.length ≤ Usize.max
    | _ => ∃ targets, containsRows g a.opens targets ∧ ∀ rows, Written g e.body rows →
        ts.length + rows.length + a.properties.val.length + targets.length ≤ Usize.max

def Limits (g : graph.Graph) (s : scope.Scopes) (ts : Jobs) : scope.Task → Prop
  | .Enter e => ∀ a l, g.bodies.val[e.body.val]? = some a →
      s.levels.val[e.body.val]? = some l → l.ingress = none → Allocation g s ts e a
  | .Visit n _ => s.sites.val[n.val]? = some none → ts.length < Usize.max
  | .Children n _ _ => ts.length + 2 ≤ Usize.max ∧
      ∀ q xs, g.nodes.val[n.val]? = some q → children g q.term = some xs → xs.length ≤ Usize.max

theorem Permitted.limits {x} (ok : Permitted g p s ts x) : Limits g s ts x := by
  cases ok with
  | shared taken occupied =>
    intro _ _ _ here clear
    cases Option.some.inj (taken.symm.trans here)
    exact (occupied clear).elim
  | openLevel slot _ =>
    intro a _ found _ _
    cases Option.some.inj (found.symm.trans slot.body)
    exact ⟨slot.capacity,slot.slots,slot.rows,slot.tasks⟩
  | present _ old => intro blank;rw [blank] at old;cases old
  | occurrence _ _ _ _ room _ => exact fun _ => room
  | childrenAt _ _ read order space room =>
    refine ⟨room,?_⟩
    intro _ _ found listed
    cases Option.some.inj (found.symm.trans read)
    cases Option.some.inj (listed.symm.trans order)
    exact space

theorem Anchored.container_alive (located : Anchored g s (.Enter e)) :
    hasParent s (container s e) := by
  obtain ⟨_,_,parent,ancestry⟩ := located
  unfold container
  unfold Ancestors at ancestry
  cases kind : e.ingress <;> rw [kind] at ancestry
  case Arm => exact ancestry
  case Inline =>
    obtain ⟨x,hit,owner⟩ := ancestry
    simpa [hit] using owner
  all_goals exact parent

theorem Census.enter (count : Census g s) (root : hasParent s p.owner)
    (located : Anchored g s (.Enter e)) (space : Limits g s ts (.Enter e)) :
    Permitted g p s ts (.Enter e) := by
  have inside := located.1
  have level : e.body.val < s.levels.val.length := by rwa [count.levels]
  have atBody := List.getElem?_eq_getElem inside
  have atLevel := List.getElem?_eq_getElem level
  by_cases occupied : s.levels.val[e.body.val].ingress ≠ none
  · exact .shared atLevel occupied
  have blank := not_not.mp occupied
  obtain ⟨_,outer,known⟩ := located.container_alive
  have distinct : e.body ≠ container s e := by
    intro eq
    rw [←eq] at outer
    cases Option.some.inj (outer.symm.trans atLevel)
    exact known blank
  obtain ⟨clear,order,regions,unused,capacity⟩ := count.level_room atLevel blank outer
  have grant := space _ _ atBody atLevel blank
  refine .openLevel ⟨atLevel,blank,clear,outer,distinct,atBody,grant.properties,
    by rw [count.indexed];exact located.2.1,order,regions,unused,capacity,
    grant.captures,grant.output,grant.pending⟩ ?_
  unfold lexical
  split
  · exact root
  exact located.2.2.1

end RustM4.Ownership
