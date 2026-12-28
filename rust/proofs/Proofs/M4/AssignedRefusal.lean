import Proofs.M4.AssignedLocation

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part} {root : Part} {order : admission.order.Order}
  {i : graph.Instance} {a : graph.Algorithm} {tag : Usize}

theorem aliasNode {target : graph.Node} {ref flag}
    (table : Table g d) (here : preflight.Part.Body i ∈ d.nodes)
    (read : g.bodies.val[i.val]? = some a)
    (kind : a.kind = .Alias target ref flag) :
    ∃ node, g.nodes.val[target.val]? = some node := by
  have edges := table.read _ here
  have closed := table.closed _ here
  generalize d.children (.Body i) = es at edges closed
  cases edges with
  | body other _ _ =>
    cases Option.some.inj (other.symm.trans read)
    have mem : preflight.Part.Expr target ∈ d.nodes :=
      closed (rowEdge target) (by simp [bodyEdges,contents,payload,kind])
    have next := table.read _ mem
    generalize d.children (.Expr target) = fs at next
    cases next with
    | expr get _ => exact ⟨_,get⟩

theorem locatedBlame {c : admission.Conflict} (table : Table g d) (here : root ∈ d.nodes)
    (choice : FirstConflict g acc d root (some c)) :
    ∃ loc, Admit.blame g c = some loc := by
  obtain ⟨mem,b,read⟩ := blameAddress table here choice
  unfold Admit.blame
  split
  · cases kind : b.kind
    case Alias target ref flag =>
      obtain ⟨node,get⟩ := aliasNode table mem read kind
      exact ⟨node.site,by simp [read,kind,get]⟩
    all_goals exact ⟨none,by simp [read,kind]⟩
  exact ⟨none,rfl⟩

theorem refused {e ps c} (table : Table g d) (here : Admit.start e ∈ d.nodes)
    (tokens : admission.provenance.verify g ps = .ok none)
    (read : admission.order.declarations g (Admit.start e) = .ok order)
    (conflict : admission.declarations.conflict g acc order = .ok (some c))
    (choice : FirstConflict g acc d (Admit.start e) (some c)) :
    ∃ loc, Admit.blame g c = some loc ∧
      admission.identified g acc e ps = .ok (.Refused ⟨.Declaration c,loc⟩) := by
  obtain ⟨loc,source⟩ := locatedBlame table here choice
  exact ⟨loc,source,Admit.Checked.run (.declaration tokens read conflict source)⟩

theorem noDeclaration {e ps} (sequence : Sequence g d (Admit.start e) order)
    (tokens : admission.provenance.verify g ps = .ok none)
    (read : admission.order.declarations g (Admit.start e) = .ok order)
    (noneFound : admission.declarations.conflict g acc order = .ok none)
    (tour : Tour d [] [Admit.start e] xs) :
    (xs.findSome? (sameLevel g) = none →
      admission.identified g acc e ps = admission.validation.check g order (Admit.start e)) ∧
    (∀ m, xs.findSome? (sameLevel g) = some m →
      ∃ p, g.members.val[m.val]? = some p ∧
        admission.identified g acc e ps = .ok (.Refused ⟨.Duplicate m,p.site⟩)) := by
  have facts := (Admit.Walk.unique sequence tour).2
  constructor
  · intro noName
    simp [admission.identified,tokens,Admit.part,read,noneFound,facts.duplicate,noName]
  intro m hit
  obtain ⟨p,get⟩ := repeated hit
  exact ⟨p,get,Admit.Checked.run (.duplicate tokens read noneFound (facts.duplicate.trans hit) get)⟩

end RustM4.Written.Keys
