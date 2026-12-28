import Proofs.M4.DeclarationGraph
import Proofs.M4.DeclarationsRun

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2 ParentGraph

variable {g : graph.Graph} {n : Nat}

theorem registered_order {s : host.Submission} {e : host.Entry} {a}
    {d : Diagram} {r : Network}
    (fresh : Registered s) (pack : Registration.Packed s.arena s.access s.parents.val g a)
    (valid : WellFormed s e g a) (t : Tables g s.arena.bodies.val.length)
    (layout : Layout g .Evaluation d) (spec : Describes g r)
    (start : Admit.start e ∈ d.nodes) (all : d.nodes = vertices g) (nodes : r.nodes = d.nodes)
    (edges : r.children = d.edges) (below : Below d (Admit.start e) 300) (space : ScanSpace s) :
    ∃ b st, Admit.Walk.Table g b ∧ Admit.start e ∈ b.nodes ∧ b.nodes.Nodup ∧
      (∀ p, p ∈ b.nodes ↔ Reached r (Admit.start e) p) ∧
      admission.order.declarations g (Admit.start e) = .ok st ∧
      Admit.Walk.Sequence g b (Admit.start e) st := by
  obtain ⟨views,room,total⟩ := registered_space fresh pack space
  have sub : Submitted s.arena.bodies.val.length (Admit.start e) := by
    have bound := valid.2.1
    cases e with
    | Algorithm i => exact bound
    | Expression _ => trivial
  have cost : 2 * r.nodes.length + 2 ≤ Usize.max := by rw [nodes,all,size]; exact room
  obtain ⟨b,ok,root,unique,domain⟩ := orient t layout spec start nodes edges below sub views cost total
  obtain ⟨st,run,visit⟩ := Admit.Walk.declarations ok root
  exact ⟨b,st,ok,root,unique,domain,run,visit⟩

end RustM4.Host.Storage
