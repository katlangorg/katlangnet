import Relations.M4.Decisions

namespace RustM4.Support

open Aeneas.Std katlang_kernel

/-- Domain-specific invariants of the state and decoding of a completed
reading. Both searches use one classifier, including the trials that
withdraw a subset of the originally positive links. -/
structure Outlook where
  ready : graph.Graph → Reading → Prop
  computed : Assignment → Reading → Prop
  meaning : Meaning

def policy (d : Domain) (o : Outlook) (prior : Option Assignment) : Policy :=
  ⟨prior,Defensible d.links.val o.meaning prior,Chosen prior,o.ready,o.computed⟩

end RustM4.Support
