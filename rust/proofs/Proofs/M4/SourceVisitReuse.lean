import Proofs.M4.SourceVisitSpine

/-! A memo hit compares names from the selected rows. The physical
children may include pending clauses. Transport across an alias target
also needs the producer to exclude alias definitions at pending bodies.
Keep that source fact separate from the child and table arguments. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open HostRules.Regions

variable {g : graph.Graph} {i : graph.Node} {r : Network} {R : Store}
    {keep : graph.Instance → Bool}

private theorem selected_owner {j : graph.Instance} {m : graph.Name} {k : graph.Instance}
    (here : Examined g i r (.Body j)) (decl : declared g j m = some k) :
    OpenAt (selected g r) (.Expr i) (.Body j) := by
  apply here.live
  unfold declared body at decl
  cases read : g.bodies.val[j.val]? with
  | none => simp [read] at decl
  | some a =>
    cases wait : a.pending with
    | true => simp [read,wait] at decl
    | false => simp [available,read,wait]

theorem VisitNames.reach (vis : VisitNames g i r R keep)
    (empty : g.levels.val = []) (bounds : Remaining g)
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true) :
    Reach g keep (Examined g i r) (Incoming g R) := by
  constructor
  · intro f cs c here down mem
    exact here.child vis.active empty bounds down mem
  · intro j t n here tar lead need
    exact source_protects vis.active vis.needs vis.listed (here.live (targets j t tar))
      (.inl ⟨j,t,rfl,tar,lead,need⟩)
  · intro j m k here decl
    obtain ⟨seen,pass⟩ := vis.member (selected_owner here decl) decl
    exact ⟨seen,fun n need => pass n need.2⟩
  · intro j t h ns e k here tar path get shape
    obtain ⟨atTarget,escape⟩ := vis.alias_target (here.live (targets j t tar)) tar
    obtain ⟨atHead,pass⟩ := vis.spine path atTarget
    obtain ⟨inside,edge⟩ := vis.term (a := Structural.bare (.Body k)) atHead get
      (by simp [Structural.termEdges,shape])
    exact ⟨inside,fun n need => escape n (pass n (edge n need.2))⟩
  · intro j p title cs c n here down mem need
    obtain ⟨live,_,read,hit⟩ := Examined.below empty bounds here down mem
    exact vis.protect live read hit need.2
  · intro f cs c n here down mem nonBody nonLevel need
    obtain ⟨live,_,read,hit⟩ := here.below empty bounds down mem
    have relevant : Relevant g f.part ∧ level f.part = none := by
      generalize f.part = p at nonBody nonLevel ⊢
      cases p <;> simp [Relevant,level]
      · exact nonBody _ rfl
      · exact nonLevel _ rfl
    exact ⟨relevant.1,vis.up live read hit relevant.1 relevant.2 need.2⟩

theorem VisitNames.reuse (vis : VisitNames g i r R keep)
    (empty : g.levels.val = []) (bounds : Remaining g)
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true)
    {q : Structural.Part} {slots : List admission.aliases.Level} {place : Usize}
    {p : Path} {title : Option graph.Name}
    (here : Examined g i r q) (good : Good g R keep slots q place)
    (same : Placed g R slots q place p) : Passes g keep ⟨q,p,title⟩ := by
  obtain ⟨f,rfl,pass,placed⟩ := good
  exact pass.move (vis.reach empty bounds targets) here p title (placed.agree same)

end RustM4.SourceAdmission
