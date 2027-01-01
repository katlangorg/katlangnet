import Proofs.M4.SourceLocatingApart
import Proofs.M4.SourceScheduledSettlementEntry
import Proofs.M4.SourceSettlingTrees

/-! The inspection of the loaded program charges a frame for each expression on
a path. So every recorded expression has a small depth. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel Ownership Structural SourceScheduledTables SourceScheduledSettlement
open SourceScheduledChecks (Deep)

variable {g : graph.Graph} {d : Diagram} {n : graph.Node}

private theorem charged (form : Layout g .Source d) {k : Nat} (h : Under d k (.Expr n)) :
    0 < d.weight (.Expr n) := by
  obtain ⟨_,charge⟩ := form.charges _ h.1 none
  generalize d.weight (.Expr n) = w at charge
  cases charge with
  | @expr _ e _ =>
    cases e.term <;> simp [frames]

private theorem operands {xs : List graph.Node} {x : Address} (hit : x ∈ arguments xs) :
    x.1 ∈ xs := by
  obtain ⟨⟨n,k⟩,mem,rfl⟩ := List.mem_map.mp hit
  exact (List.mem_zipIdx' mem).2 ▸ List.getElem_mem _

/-- Each part is reached by one edge, or through a stored row. -/
private theorem reached {t : graph.Term} {xs : List Address} (order : children g t = some xs)
    {x : Address} (hit : x ∈ xs) : rowEdge x.1 ∈ termEdges t xs ∨ ∃ r b v,
      bare (.Rows r b) ∈ termEdges t xs ∧ g.rows.val[r.val]? = some v ∧ x.1 ∈ v.val := by
  cases t <;> simp only [children,termEdges] at order ⊢
  case Capture r | List r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨r,_,v,List.mem_cons_self,read,mem⟩
  case Call f r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp hit with rfl | rest
    · exact .inl List.mem_cons_self
    exact .inr ⟨r,_,v,List.mem_cons_of_mem _ List.mem_cons_self,read,operands rest⟩
  case Select m r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp hit with rfl | rest
    · exact .inl List.mem_cons_self
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp rest
    exact .inr ⟨r,_,v,List.mem_cons_of_mem _ List.mem_cons_self,read,mem⟩
  case Dot m k y args c =>
    cases args with
    | none =>
      cases Option.some.inj order
      rcases List.mem_cons.mp hit with rfl | rest
      · exact .inl List.mem_cons_self
      cases List.mem_singleton.mp rest
      exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
    | some r =>
      obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
      rcases List.mem_cons.mp hit with rfl | rest
      · exact .inl List.mem_cons_self
      rcases List.mem_cons.mp rest with rfl | rest
      · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
      exact .inr ⟨r,false,v,by simp,read,operands rest⟩
  case Block =>
    cases Option.some.inj order
    cases hit
  all_goals exact .inl (List.mem_map_of_mem (f := fun x : Address => rowEdge x.1) hit)

/-- An inspected expression is as deep as its charges say. -/
private theorem under_deep (form : Layout g .Source d) :
    ∀ k n, Under d k (.Expr n) → Deep g k n := by
  intro k
  induction k with
  | zero =>
    intro n h
    have low := h.2.first
    have one := charged form h
    omega
  | succ k ih =>
    intro n h
    have one := charged form h
    have below := fun x hit => (h.step form (x := x) hit).raise (m := k) (by omega)
    have arcs : Children g false (.Expr n) (d.edges (.Expr n)) := form.arcs _ h.1
    generalize d.edges (.Expr n) = xs at arcs below
    cases arcs with
    | @expr _ e ys read order =>
      refine .intro read order fun x hit => ?_
      rcases reached order hit with edge | ⟨r,b,v,edge,row,at_⟩
      · exact ih _ (below _ edge)
      exact ih _ ((below _ edge).entry form row at_)

/-- Every recorded expression of a settled program has a small depth. -/
theorem settled_deep {l : Loaded} {a : Analysis} {s f k m}
    (state : Schedule.Settled l a s f k m) (n : graph.Node) (here : SourceSettling.Placed s n) :
    Deep a.program 300 n := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,built⟩ := opened start
  have kept := Settlement.tracks run
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,load,image,edges,entered⟩ := input
  rw [same]
  obtain ⟨_,direct⟩ := acquired_names load
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,top,kind,_⟩,⟨_,_,group,other,_⟩,_⟩ :=
    Idle.acquired_catalogue image
  have shape : Shape l.program :=
    ⟨(image.reserved read ParserRoom.Meter.parser_storage).rows,direct⟩
  have outside : ∀ b, l.program.bodies.val[l.prelude.owner.val]? = some b ∨
      l.program.bodies.val[l.prelude.math.val]? = some b → b.kind ≠ .Inferred := by
    rintro b (hit | hit)
    · cases Option.some.inj (top.symm.trans hit)
      simp [kind]
    cases Option.some.inj (group.symm.trans hit)
    simp [other]
  have enter : l.root = some i := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,check,_,views⟩ := first_walk read image edges
  cases Result.ok_injective (check.symm.trans entered.2.2)
  obtain ⟨view,form,all,below,_⟩ := views i enter
  have held {x : Part} : x ∈ view.nodes ↔ Host.Storage.InRange l.program x := by
    rw [all]
    exact Host.Storage.within ..
  obtain ⟨last,track,_,_,flags⟩ := tracked shape outside first.owners form (by
    intro j hit
    cases Option.some.inj (enter.symm.trans hit)
    obtain ⟨_,_,_,stored⟩ := image.position read enter
    exact ⟨held.mpr (List.getElem?_eq_some_iff.mp stored).choose,below.mp rfl⟩)
  obtain ⟨x,mem,hit⟩ := here
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
  have place : (s.levels.val.map Settlement.position)[j]? = some (Settlement.position x) := by
    rw [List.getElem?_map,at_]
    rfl
  rw [kept.levels,List.getElem?_map] at place
  obtain ⟨y,was,eq⟩ := Option.map_eq_some_iff.mp place
  have one : y.occurrences = x.occurrences := by
    cases x
    cases y
    cases eq
    rfl
  have low := (List.getElem?_eq_some_iff.mp was).choose
  have low' := flags.length_eq.symm ▸ low
  have pair := flags.get low' low
  simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp was).choose_spec] at pair
  refine under_deep form 300 n (track.uses _ (List.getElem_mem low') n ?_)
  rw [← pair.2.2.2,one]
  exact hit

end RustM4.Configured.SourceLocating
